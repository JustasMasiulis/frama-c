(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

open Cil_types

module VSet = Cil_datatype.Varinfo.Set
module VMap = Cil_datatype.Varinfo.Map

type direction =
  | Inc
  | Dec

let rec strip_int_casts (e : exp) : exp =
  match e.enode with
  | CastE (typ, e') when Ast_types.C.is_integral typ -> strip_int_casts e'
  | _ -> e

let is_var (vi : varinfo) (e : exp) : bool =
  match (strip_int_casts e).enode with
  | Lval (Var v, NoOffset) -> Cil_datatype.Varinfo.equal v vi
  | _ -> false

let positive_int_const (e : exp) : Z.t option =
  match (strip_int_casts e).enode with
  | Const (CInt64 (n, _, _)) when Z.gt n Z.zero -> Some n
  | Const (CChr c) when Char.code c > 0 -> Some (Z.of_int (Char.code c))
  | _ -> None

let is_zero_const (e : exp) : bool =
  match (strip_int_casts e).enode with
  | Const (CInt64 (n, _, _)) -> Z.equal Z.zero n
  | _ -> false

let is_unsigned_var (vi : varinfo) : bool =
  match Ast_types.C.unroll_node vi.vtype with
  | TInt ik -> not (Cil.isSigned ik)
  | TEnum ei -> not (Cil.isSigned ei.ekind)
  | _ -> false

let is_integral_var (vi : varinfo) : bool =
  Ast_types.C.is_integral vi.vtype

let is_vi_minus_one (vi : varinfo) (e : exp) : bool =
  match (strip_int_casts e).enode with
  | BinOp (MinusA, lhs, rhs, _) ->
    is_var vi lhs &&
    (match positive_int_const rhs with Some n -> Z.equal n Z.one | None -> false)
  | BinOp (PlusA, lhs, rhs, _) ->
    (is_var vi lhs &&
     match (strip_int_casts rhs).enode with
     | Const (CInt64 (n, _, _)) -> Z.equal n Z.minus_one
     | _ -> false)
  | _ -> false

(* Resolve a single-step local temporary assignment in the same block, e.g.
   tmp = pending - 1; pending = pending & tmp; *)
let resolve_temp temps (e : exp) : exp =
  match (strip_int_casts e).enode with
  | Lval (Var v, NoOffset) ->
    (match VMap.find_opt v temps with Some rhs -> rhs | None -> e)
  | _ -> e

let classify_rhs temps (vi : varinfo) (rhs : exp) : direction option =
  let rhs = resolve_temp temps rhs in
  match (strip_int_casts rhs).enode with
  | BinOp (PlusA, a, b, _) ->
    if (is_var vi a && Option.is_some (positive_int_const b))
    || (is_var vi b && Option.is_some (positive_int_const a))
    then Some Inc
    else None
  | BinOp (MinusA, a, b, _) ->
    if is_var vi a && Option.is_some (positive_int_const b) then Some Dec
    else None
  | BinOp (BAnd, a, b, _) when is_unsigned_var vi ->
    let a' = resolve_temp temps a in
    let b' = resolve_temp temps b in
    if (is_var vi a && is_vi_minus_one vi b')
    || (is_var vi b && is_vi_minus_one vi a')
    then Some Dec
    else None
  | BinOp (Shiftrt, a, b, _) when is_unsigned_var vi ->
    if is_var vi a && Option.is_some (positive_int_const b) then Some Dec
    else None
  | BinOp (Div, a, b, _) when is_unsigned_var vi ->
    let a' = resolve_temp temps a in
    let ge2 = match positive_int_const b with
      | Some n -> Z.geq n (Z.of_int 2)
      | None -> false
    in
    if ge2 && (is_var vi a' || is_vi_minus_one vi a') then Some Dec
    else None
  | _ -> None

type body_info = {
  modified : VSet.t;
  disqualified : VSet.t;
  updates : (exp * exp VMap.t) list VMap.t;
}

let c_addrof_in_kf (kf : kernel_function) : VSet.t =
  let taken = ref VSet.empty in
  (match kf.fundec with
   | Definition (fd, _) ->
     let vis = object
       inherit Cil.nopCilVisitor
       method! vexpr e =
         (match e.enode with
          | AddrOf (Var vi, _) | StartOf (Var vi, _) ->
            taken := VSet.add vi !taken
          | _ -> ());
         Cil.DoChildren
     end in
     ignore (Cil.visitCilBlock vis fd.sbody)
   | Declaration _ -> ());
  !taken

let analyze_body (c_addrof : VSet.t) (block : block) : body_info =
  let modified = ref VSet.empty in
  let disqualified = ref c_addrof in
  let updates : (exp * exp VMap.t) list VMap.t ref = ref VMap.empty in
  let temps : exp VMap.t ref = ref VMap.empty in
  let add_update vi rhs =
    let prev = Option.value ~default:[] (VMap.find_opt vi !updates) in
    updates := VMap.add vi ((rhs, !temps) :: prev) !updates
  in
  let visitor = object
    inherit Cil.nopCilVisitor
    method! vstmt s =
      (* Reset simple temp map at control-flow boundaries *)
      (match s.skind with
       | Instr _ -> ()
       | _ -> temps := VMap.empty);
      Cil.DoChildren
    method! vinst i =
      begin match i with
        | Set ((Var vi, NoOffset), rhs, _) ->
          modified := VSet.add vi !modified;
          add_update vi rhs;
          if vi.vtemp || not vi.vglob then
            temps := VMap.add vi rhs !temps
          else
            temps := VMap.remove vi !temps
        | Set ((Var vi, _), _, _) ->
          modified := VSet.add vi !modified;
          disqualified := VSet.add vi !disqualified;
          temps := VMap.remove vi !temps
        | Call (Some (Var vi, _), _, _, _) ->
          modified := VSet.add vi !modified;
          disqualified := VSet.add vi !disqualified;
          temps := VMap.empty
        | Call (None, _, _, _) ->
          temps := VMap.empty
        | Asm (_, _, ext, _) ->
          (match ext with
           | None -> ()
           | Some e ->
             List.iter (fun (_, _, (lh, _)) ->
               match lh with
               | Var vi ->
                 modified := VSet.add vi !modified;
                 disqualified := VSet.add vi !disqualified
               | Mem _ -> ()
             ) e.asm_outputs);
          temps := VMap.empty
        | _ -> ()
      end;
      Cil.DoChildren
    method! vexpr e =
      begin match e.enode with
        | AddrOf (Var vi, _) | StartOf (Var vi, _) ->
          disqualified := VSet.add vi !disqualified
        | _ -> ()
      end;
      Cil.DoChildren
  end in
  ignore (Cil.visitCilBlock visitor block);
  { modified = !modified; disqualified = !disqualified; updates = !updates }

let var_direction (info : body_info) (vi : varinfo) : direction option =
  if vi.vglob || not (is_integral_var vi)
     || VSet.mem vi info.disqualified
  then None
  else
    match VMap.find_opt vi info.updates with
    | None | Some [] -> None
    | Some rhs_list ->
      let dirs = List.map (fun (rhs, temps) -> classify_rhs temps vi rhs) rhs_list in
      match dirs with
      | Some d :: rest when List.for_all (fun x -> x = Some d) rest -> Some d
      | _ -> None

let rec exp_uses_modified (modified : VSet.t) (e : exp) : bool =
  match e.enode with
  | Const _ | SizeOf _ | SizeOfE _ | AlignOf _ | AlignOfE _ -> false
  | Lval (Var v, NoOffset) -> VSet.mem v modified || Ast_types.C.has_qualifier "volatile" v.vtype
  | Lval (Var v, _) -> VSet.mem v modified || Ast_types.C.has_qualifier "volatile" v.vtype
  | Lval (Mem e', _) -> exp_uses_modified modified e'
  | UnOp (_, e', _) | CastE (_, e') -> exp_uses_modified modified e'
  | BinOp (_, e1, e2, _) -> exp_uses_modified modified e1 || exp_uses_modified modified e2
  | AddrOf _ | StartOf _ -> true

let is_empty_block (b : block) : bool =
  List.for_all (fun s -> match s.skind with Instr (Skip _) -> true | _ -> false) b.bstmts

let rec block_immediately_exits (b : block) : bool =
  match b.bstmts with
  | [] -> false
  | s :: _ ->
    match s.skind with
    | Break _ | Return _ -> true
    | Block b' -> block_immediately_exits b'
    | Instr (Skip _) -> block_immediately_exits { b with bstmts = List.tl b.bstmts }
    | _ -> false

let negate_cond (e : exp) : exp =
  match e.enode with
  | UnOp (LNot, e', _) -> e'
  | BinOp (Lt, a, b, t) -> { e with enode = BinOp (Ge, a, b, t) }
  | BinOp (Le, a, b, t) -> { e with enode = BinOp (Gt, a, b, t) }
  | BinOp (Gt, a, b, t) -> { e with enode = BinOp (Le, a, b, t) }
  | BinOp (Ge, a, b, t) -> { e with enode = BinOp (Lt, a, b, t) }
  | BinOp (Eq, a, b, t) -> { e with enode = BinOp (Ne, a, b, t) }
  | BinOp (Ne, a, b, t) -> { e with enode = BinOp (Eq, a, b, t) }
  | _ -> Cil.new_exp ~loc:e.eloc (UnOp (LNot, e, Cil_const.intType))

type stay_formula =
  | Atom of exp
  | And of stay_formula list
  | Or of stay_formula list

let rec extract_if_guard (s : stmt) : stay_formula option =
  match s.skind with
  | Block b -> extract_block_guard b
  | If (cond, tb, eb, _) ->
    if block_immediately_exits eb then begin
      match extract_block_guard tb with
      | Some sub -> Some (And [Atom cond; sub])
      | None when is_empty_block tb -> Some (Atom cond)
      | None -> Some (Atom cond)
    end else if block_immediately_exits tb then begin
      let stay = negate_cond cond in
      match extract_block_guard eb with
      | Some sub -> Some (And [Atom stay; sub])
      | None when is_empty_block eb -> Some (Atom stay)
      | None -> Some (Atom stay)
    end else if is_empty_block tb then begin
      (* if (cond) {} else { if (cond2) {} else break; } -> cond || cond2 *)
      match extract_block_guard eb with
      | Some sub -> Some (Or [Atom cond; sub])
      | None -> None
    end else if is_empty_block eb then begin
      match extract_block_guard tb with
      | Some sub -> Some (Or [Atom (negate_cond cond); sub])
      | None -> None
    end else None
  | _ -> None

and extract_block_guard (b : block) : stay_formula option =
  let rec skip = function
    | [] -> None
    | { skind = Instr (Skip _); _ } :: tl -> skip tl
    | s :: _ -> extract_if_guard s
  in
  skip b.bstmts

let exp_to_int_term (e : exp) : term option =
  try
    let t = Logic_utils.expr_to_term ~coerce:true e in
    (match t.term_type with Linteger -> Some t | Ctype ty when Ast_types.C.is_integral ty -> Some t | _ -> None)
  with _ -> None

let mk_sub ~loc (a : term) (b : term) : term =
  Logic_const.term ~loc (TBinOp (MinusA, a, b)) Linteger

let mk_add ~loc (a : term) (b : term) : term =
  Logic_const.term ~loc (TBinOp (PlusA, a, b)) Linteger

let var_of_exp (e : exp) : varinfo option =
  match (strip_int_casts e).enode with
  | Lval (Var vi, NoOffset) -> Some vi
  | _ -> None

let variant_for_atom ~loc (info : body_info) (e : exp) : (varinfo * term) option =
  let e = strip_int_casts e in
  let try_inc vi bound =
    if var_direction info vi = Some Inc && not (exp_uses_modified info.modified bound) then
      match exp_to_int_term bound, exp_to_int_term (Cil.evar ~loc vi) with
      | Some tb, Some tv -> Some (vi, mk_sub ~loc tb tv)
      | _ -> None
    else None
  in
  let try_dec vi bound =
    if var_direction info vi = Some Dec && not (exp_uses_modified info.modified bound) then
      match exp_to_int_term (Cil.evar ~loc vi) with
      | None -> None
      | Some tv ->
        if is_zero_const bound then Some (vi, tv)
        else
          match exp_to_int_term bound with
          | Some tb -> Some (vi, mk_sub ~loc tv tb)
          | None -> None
    else None
  in
  match e.enode with
  | BinOp ((Lt | Le | Ne), lhs, rhs, _) ->
    (match var_of_exp lhs with
     | Some vi ->
       (match try_inc vi rhs with
        | Some r -> Some r
        | None ->
          match e.enode with
          | BinOp (Ne, _, _, _) -> try_dec vi rhs
          | _ -> None)
     | None ->
       match var_of_exp rhs with
       | Some vi ->
         (match e.enode with
          | BinOp (Ne, _, _, _) ->
            (match try_inc vi lhs with Some r -> Some r | None -> try_dec vi lhs)
          | _ -> try_dec vi lhs)
       | None -> None)
  | BinOp ((Gt | Ge), lhs, rhs, _) ->
    (match var_of_exp lhs with
     | Some vi -> try_dec vi rhs
     | None ->
       match var_of_exp rhs with
       | Some vi -> try_inc vi lhs
       | None -> None)
  | Lval (Var vi, NoOffset) ->
    try_dec vi (Cil.zero ~loc)
  | _ -> None

let rec variant_for_formula ~loc (info : body_info) (f : stay_formula) : (VSet.t * term) option =
  match f with
  | Atom e ->
    Option.map (fun (vi, t) -> VSet.singleton vi, t) (variant_for_atom ~loc info e)
  | And fs ->
    List.find_map (variant_for_formula ~loc info) fs
  | Or fs ->
    let rec combine acc_vars acc_term = function
      | [] -> Some (acc_vars, acc_term)
      | x :: xs ->
        match variant_for_formula ~loc info x with
        | None -> None
        | Some (vs, t) ->
          if not (VSet.is_empty (VSet.inter acc_vars vs)) then None
          else combine (VSet.union acc_vars vs) (mk_add ~loc acc_term t) xs
    in
    (match fs with
     | [] -> None
     | x :: xs ->
       match variant_for_formula ~loc info x with
       | None -> None
       | Some (vs, t) -> combine vs t xs)

let synthesize (kf : kernel_function) (stmt : stmt) : term option =
  match stmt.skind with
  | Loop (_, block, loc, _, _) ->
    (match extract_block_guard block with
     | None -> None
     | Some formula ->
       let c_addrof = c_addrof_in_kf kf in
       let info = analyze_body c_addrof block in
       Option.map snd (variant_for_formula ~loc info formula))
  | _ -> None
