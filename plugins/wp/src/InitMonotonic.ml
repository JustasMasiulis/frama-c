(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

open Lang
open Lang.F
open Qed.Logic

let dkey = Wp_parameters.register_category "init-monotonic"

let starts_with s pre =
  let ls = String.length s and lp = String.length pre in
  ls >= lp && String.sub s 0 lp = pre

(* WP's MemLoader generates structural initialization predicates [IsInit_*] and
   [IsInitArray*] strictly as positive conjunctions / universals of [Aget] on
   initialization chunks. They are therefore monotone in their init-chunk
   arguments. *)
let is_generated_is_init (f : lfun) : bool =
  match f with
  | Lang.LFUN { m_name; _ } ->
    starts_with m_name "IsInit_" || starts_with m_name "IsInitArray"
  | _ -> false

(* Walk a chain of monotonic boolean updates [m0[k1 <- true]...[kn <- true]],
   returning [(m0, {k1, ..., kn})]. Only accepts updates whose stored value is
   syntactically [e_true]. *)
let rec peel_true_sets forced t =
  match F.repr t with
  | Aset (m, k, v) when F.equal v e_true ->
    peel_true_sets (Tset.add k forced) m
  | _ -> t, forced

(* [dominates visited parents hi lo] holds only when [hi >= lo] pointwise on
   the boolean / boolean-array lattice: every location initialized in [lo] is
   provably initialized in [hi]. *)
let dominates (parents : (term * Tset.t) Tmap.t) (hi : term) (lo : term) : bool =
  let rec aux visited hi_base forced lo =
    if F.equal hi_base lo then true
    else
      let lo_match =
        match F.repr lo with
        | Aset (lo0, k, v) when Tset.mem k forced || F.equal v e_false ->
          aux visited hi_base forced lo0
        | _ -> false
      in
      if lo_match then true
      else if Tset.mem hi_base visited then false
      else
        match Tmap.find hi_base parents with
        | base, keys ->
          aux (Tset.add hi_base visited) base (Tset.union forced keys) lo
        | exception Not_found -> false
  in
  if F.equal hi lo then true
  else if F.equal hi e_true then true
  else
    let hi_base, forced = peel_true_sets Tset.empty hi in
    aux Tset.empty hi_base forced lo

let add_known known m p =
  let s = try Tmap.find m known with Not_found -> Tset.empty in
  Tmap.add m (Tset.add p s) known

type quant_aget = {
  q_vars : Vars.t;
  q_guards : term list;
  q_map : term;
  q_pat : term;
}

type quant_init = {
  qi_vars : Vars.t;
  qi_guards : term list;
  qi_fun : lfun;
  qi_args : term list;
}

type state = {
  known : Tset.t Tmap.t;
  parents : (term * Tset.t) Tmap.t;
  known_inits : (lfun * term list) list;
  quants : quant_aget list;
  quant_inits : quant_init list;
  facts : Tset.t;
}

let empty_state = {
  known = Tmap.empty;
  parents = Tmap.empty;
  known_inits = [];
  quants = [];
  quant_inits = [];
  facts = Tset.empty;
}

let rec split_imply acc t =
  match F.repr t with
  | Imply (hs, body) -> split_imply (List.rev_append hs acc) body
  | _ -> List.rev acc, t

let record_mono_eq lhs rhs st =
  if F.lc_closed lhs && F.lc_closed rhs then
    let base, keys = peel_true_sets Tset.empty rhs in
    if not (Tset.is_empty keys) && not (F.equal lhs base) then
      let known = Tset.fold (fun k acc -> add_known acc lhs k) keys st.known in
      let parents = Tmap.add lhs (base, keys) st.parents in
      { st with known; parents }
    else st
  else st

let assume_quant t st =
  if not (F.lc_closed t) then st
  else
    let pool = F.pool () in
    F.add_vars pool (F.vars t);
    let ctx, body = F.e_open ~pool ~forall:true ~exists:false ~lambda:false t in
    let qvars =
      List.fold_left (fun acc (_, v) -> Vars.add v acc) Vars.empty ctx
    in
    if Vars.is_empty qvars then st
    else
      let guards, conc = split_imply [] body in
      let rec check_conc st c =
        match F.repr c with
        | And cs -> List.fold_left check_conc st cs
        | Aget (m0, pat)
          when Vars.is_empty (Vars.inter qvars (F.vars m0)) ->
          let q = { q_vars = qvars; q_guards = guards; q_map = m0; q_pat = pat } in
          { st with quants = q :: st.quants }
        | Eq (a, b) ->
          begin match F.repr a, F.repr b with
            | Aget (m0, pat), True
            | True, Aget (m0, pat)
              when Vars.is_empty (Vars.inter qvars (F.vars m0)) ->
              let q = { q_vars = qvars; q_guards = guards; q_map = m0; q_pat = pat } in
              { st with quants = q :: st.quants }
            | _ -> st
          end
        | Fun (f, args) when is_generated_is_init f ->
          let qi = { qi_vars = qvars; qi_guards = guards; qi_fun = f; qi_args = args } in
          { st with quant_inits = qi :: st.quant_inits }
        | _ -> st
      in
      check_conc st conc

let assume_literal st lit =
  let st =
    if F.lc_closed lit then { st with facts = Tset.add lit st.facts }
    else st
  in
  match F.repr lit with
  | Bind (Forall, _, _) -> assume_quant lit st
  | Aget (m, p) when F.lc_closed m && F.lc_closed p ->
    { st with known = add_known st.known m p }
  | Fun (f, args)
    when is_generated_is_init f && List.for_all F.lc_closed args ->
    { st with known_inits = (f, args) :: st.known_inits }
  | Eq (a, b) ->
    begin match F.repr a, F.repr b with
      | Aget (m, p), True when F.lc_closed m && F.lc_closed p ->
        { st with known = add_known st.known m p }
      | True, Aget (m, p) when F.lc_closed m && F.lc_closed p ->
        { st with known = add_known st.known m p }
      | _ ->
        let st = record_mono_eq a b st in
        record_mono_eq b a st
    end
  | _ -> st

(* First-order syntactic matching of [pat] (with pattern variables [qvars])
   against ground term [target]. *)
let rec match_term qvars env pat target =
  match F.repr pat with
  | Fvar x when Vars.mem x qvars ->
    begin match Vmap.find x env with
      | prev -> if F.equal prev target then Some env else None
      | exception Not_found -> Some (Vmap.add x target env)
    end
  | _ ->
    if Vars.is_empty (Vars.inter qvars (F.vars pat)) then
      if F.equal pat target then Some env else None
    else
      match F.repr pat, F.repr target with
      | Fun (f1, a1), Fun (f2, a2) when Lang.Fun.equal f1 f2 ->
        match_list qvars env a1 a2
      | Add a1, Add a2 -> match_list qvars env a1 a2
      | Mul a1, Mul a2 -> match_list qvars env a1 a2
      | Times (k1, e1), Times (k2, e2) when Z.equal k1 k2 ->
        match_term qvars env e1 e2
      | Div (a1, b1), Div (a2, b2)
      | Mod (a1, b1), Mod (a2, b2)
      | Aget (a1, b1), Aget (a2, b2) ->
        (match match_term qvars env a1 a2 with
         | None -> None
         | Some env -> match_term qvars env b1 b2)
      | Rget (a1, f1), Rget (a2, f2) when Field.equal f1 f2 ->
        match_term qvars env a1 a2
      | _ -> None

and match_list qvars env l1 l2 =
  match l1, l2 with
  | [], [] -> Some env
  | p :: ps, t :: ts ->
    (match match_term qvars env p t with
     | None -> None
     | Some env -> match_list qvars env ps ts)
  | _ -> None

let rec fact_holds facts g =
  if F.equal g e_true || Tset.mem g facts then true
  else
    match F.repr g with
    | And ps -> List.for_all (fact_holds facts) ps
    | Leq (a, b) -> Tset.mem (F.e_lt a b) facts
    | _ -> false

let guards_hold facts qvars env guards =
  let sigma = Lang.sigma () in
  Vmap.iter (fun v t -> F.Subst.add sigma (F.e_var v) t) env;
  List.for_all
    (fun g ->
       let gvars = Vars.inter qvars (F.vars g) in
       if Vars.for_all (fun v -> Vmap.mem v env) gvars then
         let g' = F.e_subst sigma g in
         fact_holds facts g'
       else false)
    guards

let is_aget_known st m p =
  let m_base, forced = peel_true_sets Tset.empty m in
  if Tset.mem p forced then true
  else
    let ground_hit =
      Tmap.fold
        (fun m0 ps acc -> acc || (Tset.mem p ps && dominates st.parents m m0))
        st.known false
    in
    if ground_hit then true
    else
      let parent_key_hit =
        match Tmap.find m_base st.parents with
        | _, keys -> Tset.mem p keys
        | exception Not_found -> false
      in
      if parent_key_hit then true
      else
        List.exists
          (fun q ->
             dominates st.parents m q.q_map &&
             match match_term q.q_vars Vmap.empty q.q_pat p with
             | None -> false
             | Some env -> guards_hold st.facts q.q_vars env q.q_guards)
          st.quants

let is_init_arg_dominated parents ah ag =
  F.equal ah ag || dominates parents ag ah

let is_init_known st f args =
  let ground_hit =
    List.exists
      (fun (f', args_h) ->
         Lang.Fun.equal f f' &&
         List.length args_h = List.length args &&
         List.for_all2 (is_init_arg_dominated st.parents) args_h args)
      st.known_inits
  in
  if ground_hit then true
  else
    List.exists
      (fun qi ->
         Lang.Fun.equal f qi.qi_fun &&
         List.length qi.qi_args = List.length args &&
         let rec match_args env hs gs =
           match hs, gs with
           | [], [] -> Some env
           | ah :: hs', ag :: gs' ->
             if Vars.is_empty (Vars.inter qi.qi_vars (F.vars ah)) then
               if is_init_arg_dominated st.parents ah ag then
                 match_args env hs' gs'
               else None
             else
               (match match_term qi.qi_vars env ah ag with
                | None -> None
                | Some env -> match_args env hs' gs')
           | _ -> None
         in
         match match_args Vmap.empty qi.qi_args args with
         | None -> false
         | Some env -> guards_hold st.facts qi.qi_vars env qi.qi_guards)
      st.quant_inits

let is_empty st =
  Tmap.is_empty st.known &&
  Tmap.is_empty st.parents &&
  st.known_inits = [] &&
  st.quants = [] &&
  st.quant_inits = []

let rewrite st e =
  match F.repr e with
  | Aget (m, p) when F.lc_closed m && F.lc_closed p ->
    if is_aget_known st m p then e_true
    else raise Not_found
  | Fun (f, args)
    when is_generated_is_init f && List.for_all F.lc_closed args ->
    if is_init_known st f args then e_true
    else raise Not_found
  | _ -> raise Not_found

let simplifier : Lang.simplifier =
  object
    val mutable st : state = empty_state

    method name = "Monotonic initialization"
    method copy = {< st = st >}

    method target _ = ()
    method infer = []
    method fixpoint = ()

    method assume p =
      let rec walk t =
        match F.repr t with
        | And ps -> List.iter walk ps
        | _ -> st <- assume_literal st t
      in
      walk (F.e_prop p)

    method equivalent_exp e =
      if is_empty st then e
      else Lang.e_subst (rewrite st) e

    method weaker_hyp p = p

    method equivalent_branch p =
      if is_empty st then p
      else Lang.p_subst (rewrite st) p

    method stronger_goal p =
      if is_empty st then p
      else
        let r = Lang.p_subst (rewrite st) p in
        if not (Lang.F.eqp r p) then
          Wp_parameters.debug ~dkey "Simplified init goal %a -> %a@."
            Lang.F.pp_pred p Lang.F.pp_pred r;
        r
  end
