(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

open Cil_types

let emitter =
  Emitter.(create "Wp.ClassInvariant" [Funspec]
             ~correctness:[Wp_parameters.ClassInvariants.parameter]
             ~tuning:[])

module Applied =
  State_builder.Hashtbl
    (Cil_datatype.Kf.Hashtbl)
    (Datatype.Unit)
    (struct
      let name = "Wp.ClassInvariant.Applied"
      let dependencies = [ Ast.self; Wp_parameters.ClassInvariants.self ]
      let size = 31
    end)

type param_kind = ByPtr | ByVal

let has_substring s sub =
  let ls = String.length s and lsub = String.length sub in
  if lsub = 0 || lsub > ls then false
  else
    let rec loop i =
      if i + lsub > ls then false
      else if String.sub s i lsub = sub then true
      else loop (i + 1)
    in
    loop 0

let is_ctor_name name =
  has_substring name "EC1" || has_substring name "EC2" || has_substring name "EC3"

let is_dtor_name name =
  has_substring name "ED0" || has_substring name "ED1" || has_substring name "ED2"

let ptr_compinfo (t : typ) : compinfo option =
  match Ast_types.C.unroll_node t with
  | TPtr t' ->
    (match Ast_types.C.unroll_node t' with
     | TComp ci -> Some ci
     | _ -> None)
  | _ -> None

let inv_param_compinfo (t : typ) : (param_kind * compinfo) option =
  match Ast_types.C.unroll_node t with
  | TComp ci -> Some (ByVal, ci)
  | TPtr t' ->
    (match Ast_types.C.unroll_node t' with
     | TComp ci -> Some (ByPtr, ci)
     | _ -> None)
  | _ -> None

let () =
  let typer _ctxt _loc _l = Ext_terms [] in
  Acsl_extension.register_behavior ~plugin:"wp" "no_invariant" typer false

let has_opt_out_attr (kf : kernel_function) : bool =
  let vi = Kernel_function.get_vi kf in
  Ast_attributes.contains "fc_no_invariant" vi.vattr ||
  Ast_attributes.contains "no_invariant" vi.vattr ||
  List.exists
    (fun b ->
       List.exists
         (fun ext ->
            String.equal ext.ext_name "no_invariant" ||
            String.equal ext.ext_name "fc_no_invariant")
         b.b_extended)
    (Annotations.behaviors kf)

let collect_type_invariants (ckey : int)
  : (string * param_kind * logic_var * logic_label list * predicate) list =
  let acc = ref [] in
  let rec visit_ga ga =
    match ga with
    | Dtype_annot (li, _) ->
      begin match li.l_profile, li.l_body with
        | [lv], LBpred p ->
          begin match lv.lv_type with
            | Ctype ty ->
              (match inv_param_compinfo ty with
               | Some (kind, ci) when ci.ckey = ckey ->
                 acc := (li.l_var_info.lv_name, kind, lv, li.l_labels, p) :: !acc
               | _ -> ())
            | _ -> ()
          end
        | _ -> ()
      end
    | Daxiomatic (_, gas, _, _) -> List.iter visit_ga gas
    | _ -> ()
  in
  Annotations.iter_global (fun _ ga -> visit_ga ga);
  List.rev !acc

let instantiate_invariant ~loc (name : string) (kind : param_kind)
    (param : logic_var) (labels : logic_label list) (body : predicate)
    (this_vi : varinfo) : predicate =
  let this_lvar = Cil.cvar_to_lvar this_vi in
  let this_term = Logic_const.tvar ~loc this_lvar in
  let vis = object
    inherit Cil.nopCilVisitor
    method! vlogic_var_use lv =
      match kind with
      | ByPtr when Cil_datatype.Logic_var.equal lv param ->
        Cil.ChangeTo this_lvar
      | _ -> Cil.DoChildren
    method! vterm_lval (host, off) =
      match kind, host with
      | ByVal, TVar lv when Cil_datatype.Logic_var.equal lv param ->
        Cil.ChangeDoChildrenPost ((TMem this_term, off), fun x -> x)
      | _ -> Cil.DoChildren
    method! vlogic_label l =
      if List.exists (Cil_datatype.Logic_label.equal l) labels then
        Cil.ChangeTo (BuiltinLabel Here)
      else Cil.DoChildren
  end in
  let p = Cil.visitCilPredicate vis body in
  { p with pred_name = [name]; pred_loc = loc }

let ensure (kf : kernel_function) : unit =
  if not (Wp_parameters.ClassInvariants.get ()) then ()
  else if Applied.mem kf then ()
  else begin
    Applied.add kf ();
    if has_opt_out_attr kf then ()
    else
      match Kernel_function.get_formals kf with
      | this_vi :: _ when String.equal this_vi.vname "this" ->
        begin match ptr_compinfo this_vi.vtype with
          | None -> ()
          | Some ci ->
            let invs = collect_type_invariants ci.ckey in
            if invs <> [] then begin
              let loc = Kernel_function.get_location kf in
              let fname = Kernel_function.get_name kf in
              let ctor = is_ctor_name fname in
              let dtor = is_dtor_name fname in
              let preds =
                List.map
                  (fun (name, kind, param, labels, body) ->
                     instantiate_invariant ~loc name kind param labels body this_vi)
                  invs
              in
              if not ctor then begin
                let reqs = List.map Logic_const.new_predicate preds in
                Annotations.add_requires emitter kf
                  ~behavior:Cil.default_behavior_name reqs
              end;
              if not dtor then begin
                let enss = List.map (fun p -> Normal, Logic_const.new_predicate p) preds in
                Annotations.add_ensures emitter kf
                  ~behavior:Cil.default_behavior_name enss
              end
            end
        end
      | _ -> ()
  end

let ensure_all () : unit =
  if Wp_parameters.ClassInvariants.get () then
    Globals.Functions.iter ensure
