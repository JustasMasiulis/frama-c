(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

(* -------------------------------------------------------------------------- *)
(* --- Letification of Goals                                              --- *)
(* -------------------------------------------------------------------------- *)

open Qed.Logic
open Lang
open Lang.F

let vmem x a = Vars.mem x (F.vars a)
let occurs xs a = Vars.intersect xs (F.vars a)

(* -------------------------------------------------------------------------- *)
(* --- Trivial Simplifications                                            --- *)
(* -------------------------------------------------------------------------- *)

module Ground =
struct

  type env = {
    base_pool : F.pool ;
    mutable ground : bool Tmap.t ;
    mutable rules : term Tmap.t ;
    mutable dom : Vars.t ;
    mutable vars : Vars.t ;
    mutable has_closed : bool ;
    mutable cache : F.sigma option ;
  }

  let rec is_ground env e =
    F.is_primitive e ||
    match F.repr e with
    | Rdef fvs ->
      begin
        try Tmap.find e env.ground
        with Not_found ->
          let r = List.for_all (fun (_, v) -> is_ground env v) fvs in
          env.ground <- Tmap.add e r env.ground ;
          r
      end
    | Fun(f, es) ->
      begin match Fun.category f with
        | Constructor ->
          begin
            try Tmap.find e env.ground
            with Not_found ->
              let r = List.for_all (is_ground env) es in
              env.ground <- Tmap.add e r env.ground ;
              r
          end
        | _ -> false
      end
    | _ -> false

  let add_sigma env a b =
    let unchanged =
      try Tmap.find a env.rules == b
      with Not_found -> a == b
    in
    if not unchanged then
      begin
        let va = F.vars a in
        if Vars.is_empty va then env.has_closed <- true ;
        env.rules <- Tmap.add a b env.rules ;
        env.dom <- Vars.union va env.dom ;
        env.vars <- Vars.union (Vars.union va (F.vars b)) env.vars ;
        env.cache <- None ;
      end

  let add_clause env h =
    add_sigma env h e_true ;
    add_sigma env (e_not h) e_false

  let crank = function
    | Function -> 0
    | Injection -> 1
    | Operator _ -> 2
    | Constructor -> 3

  let frank = function
    | ACSL _ -> 0
    | CTOR _ -> 3
    | QFUN l -> crank l.e_category
    | LFUN l -> crank l.m_category

  let reduce env a b =
    if F.is_subterm a b then add_sigma env b a else
    if F.is_subterm b a then add_sigma env a b else
      begin
        match F.repr a , F.repr b with
        | Fun(f,_) , Fun(g,_) when Wp_parameters.Reduce.get () ->
          let cmp = frank f - frank g in
          if cmp < 0 then add_sigma env a b else
          if cmp > 0 then add_sigma env b a
        | Fun(f,_) , _ when frank f = 0 ->
          add_sigma env a b
        | _ , Fun(f,_) when frank f = 0 ->
          add_sigma env b a
        | _ -> ()
      end

  let rec walk env h =
    match F.repr h with
    | True | False -> ()
    | And ps -> List.iter (walk env) ps
    | Eq(a,b) ->
      add_clause env h ;
      if is_ground env b then
        add_sigma env a b
      else
      if is_ground env a then
        add_sigma env b a
      else
        reduce env a b
    | Fun(f,[x]) ->
      begin
        add_clause env h ;
        try
          let iota = Cint.is_cint f in
          let conv = Cint.convert iota x in
          add_sigma env conv x ;
        with Not_found -> ()
      end
    | _ ->
      add_clause env h

  let build_sigma ~base_pool ~rules ~dom ~vars ~has_closed =
    let s = Lang.local ~pool:base_pool Lang.sigma () in
    Subst.add_vars s vars ;
    Subst.add_fun s (fun e -> Tmap.find e rules) ;
    if not has_closed then
      Subst.add_filter s (fun e -> Vars.intersect (F.vars e) dom) ;
    s

  let get_sigma env =
    match env.cache with
    | Some s -> s
    | None ->
      let s = build_sigma
          ~base_pool:env.base_pool
          ~rules:env.rules
          ~dom:env.dom
          ~vars:env.vars
          ~has_closed:env.has_closed
      in
      env.cache <- Some s ;
      s

  let snapshot_getter env =
    let base_pool = env.base_pool in
    let rules = env.rules in
    let dom = env.dom in
    let vars = env.vars in
    let has_closed = env.has_closed in
    let snapshot = ref env.cache in
    let get () =
      match !snapshot with
      | Some s -> s
      | None ->
        let s =
          if env.rules == rules then get_sigma env
          else build_sigma ~base_pool ~rules ~dom ~vars ~has_closed
        in
        snapshot := Some s ;
        s
    in
    dom, has_closed, get

  let e_apply env =
    if Tmap.is_empty env.rules then
      Stdlib.Fun.id
    else
      let dom, has_closed, get = snapshot_getter env in
      if has_closed then
        fun e -> F.e_subst (get ()) e
      else
        fun e ->
          if Vars.intersect (F.vars e) dom then F.e_subst (get ()) e else e

  let p_apply env =
    if Tmap.is_empty env.rules then
      Stdlib.Fun.id
    else
      let dom, has_closed, get = snapshot_getter env in
      if has_closed then
        fun p -> F.p_subst (get ()) p
      else
        fun p ->
          if Vars.intersect (F.varsp p) dom then F.p_subst (get ()) p else p

  let apply_pred env p =
    if Tmap.is_empty env.rules then p
    else if not env.has_closed && not (Vars.intersect (F.varsp p) env.dom) then p
    else F.p_subst (get_sigma env) p

  let assume env p =
    let p = apply_pred env p in
    walk env (F.e_prop p) ; p

  let top () = {
    base_pool = Lang.get_pool () ;
    ground = Tmap.empty ;
    rules = Tmap.empty ;
    dom = Vars.empty ;
    vars = Vars.empty ;
    has_closed = false ;
    cache = None ;
  }

  let copy env = { env with ground = env.ground }

  let branch env p =
    let p = apply_pred env p in
    let wa = copy env in
    let wb = copy env in
    ignore (assume wa p) ;
    ignore (assume wb (F.p_not p)) ;
    p , wa , wb

  let forward env p =
    match F.p_expr p with
    | And ps -> F.p_all (assume env) ps
    | _ -> assume env p

  let backward env p =
    match F.p_expr p with
    | And ps -> F.p_all (assume env) (List.rev ps)
    | _ -> assume env p

end

(* -------------------------------------------------------------------------- *)
(* --- Generalized Substitution                                           --- *)
(* -------------------------------------------------------------------------- *)

module Subst :
sig
  type t
  val equal : t -> t -> bool
  val pretty : string -> Format.formatter -> t -> unit

  val empty : t
  val add : var -> term -> t -> t
  val mem : var -> t -> bool
  val find : var -> t -> term
  val e_apply : t -> term -> term
  val p_apply : t -> pred -> pred

  val assume : t -> pred -> t

  val iter : (var -> term -> unit) -> t -> unit
  val class_of : t -> var -> var list
  val domain : t -> Vars.t
  val codomain : t -> Vars.t
end =
struct

  module Ceq = Qed.Partition.Make(Var)(Vars)(Vmap)

  type t = {
    dvar : Vars.t ; (* Domain of def *)
    dcod : Vars.t ; (* Codomain of def *)
    dall : Vars.t ; (* Domain of cst and def *)
    def : term Vmap.t ; (* Definitions *)
    ceq : Ceq.t ; (* Variable Classes *)
    cst : term Tmap.t ; (* Constants *)
    has_closed : bool ;
    mutable cache : F.sigma option ;
  }

  let empty = {
    dcod = Vars.empty ;
    dvar = Vars.empty ;
    dall = Vars.empty ;
    ceq = Ceq.empty ;
    def = Vmap.empty ;
    cst = Tmap.empty ;
    has_closed = false ;
    cache = None ;
  }

  let equal s1 s2 =
    Vmap.equal F.equal s1.def s2.def && Tmap.equal F.equal s1.cst s2.cst

  let mem x sigma = Vmap.mem x sigma.def
  let find x sigma = Vmap.find x sigma.def
  let iter f sigma = Vmap.iter f sigma.def

  let lookup def (e:term) =
    match F.repr e with
    | Fvar x -> Vmap.find x def
    | _ -> raise Not_found

  let filter domain (e:term) =
    Vars.intersect (F.vars e) domain

  let subst sigma =
    match sigma.cache with
    | Some s -> s
    | None ->
      let s = Lang.sigma () in
      F.Subst.add_vars s (Vars.union sigma.dall sigma.dcod) ;
      F.Subst.add_fun s (lookup sigma.def) ;
      F.Subst.add_fun s (fun e -> Tmap.find e sigma.cst) ;
      F.Subst.add_filter s (filter sigma.dall) ;
      sigma.cache <- Some s ; s

  let e_apply sigma e =
    if sigma.has_closed || Vars.intersect (F.vars e) sigma.dall
    then F.e_subst (subst sigma) e
    else e

  let p_apply sigma p =
    if sigma.has_closed || Vars.intersect (F.varsp p) sigma.dall
    then F.p_subst (subst sigma) p
    else p

  (* Returns true if [x:=a] applied to [y:=b] raises a circularity *)
  let occur_check sigma x a =
    if vmem x a then true
    else if not (Vars.mem x sigma.dcod) then false
    else
      try
        Vmap.iter
          (fun y b -> if vmem x b && vmem y a then raise Exit)
          sigma.def ;
        false
      with Exit -> true

  let add_ceq x e ceq =
    match F.repr e with
    | Fvar y -> Ceq.merge ceq x y
    | _ -> ceq

  let single x e =
    let sx = Vars.singleton x in
    {
      dvar = sx ; dall = sx ; dcod = F.vars e ;
      def = Vmap.add x e Vmap.empty ;
      ceq = add_ceq x e Ceq.empty ;
      cst = Tmap.empty ;
      has_closed = false ;
      cache = None ;
    }

  let add x e sigma =
    if Vmap.mem x sigma.def then sigma
    else
      let e = e_apply sigma e in
      if occur_check sigma x e then sigma
      else
        let def =
          if Vars.mem x sigma.dcod then
            let sx = single x e in
            Vmap.add x e (Vmap.map (fun _ d -> e_apply sx d) sigma.def)
          else
            Vmap.add x e sigma.def
        in
        {
          cst = sigma.cst ;
          def = def ;
          ceq = add_ceq x e sigma.ceq ;
          dvar = Vars.add x sigma.dvar ;
          dall = Vars.add x sigma.dall ;
          dcod = Vars.union (F.vars e) sigma.dcod ;
          has_closed = sigma.has_closed ;
          cache = None ;
        }

  let domain sigma = sigma.dvar
  let codomain sigma = sigma.dcod
  let class_of sigma x = Vars.elements (Ceq.members sigma.ceq x)

  (* --- Constants --- *)

  (* c must be closed *)
  let add_cst e c sigma =
    try
      let c0 = Tmap.find e sigma.cst in
      if compare c c0 < 0 then raise Not_found else sigma
    with Not_found ->
      let cst = Tmap.add e c sigma.cst in
      let ve = F.vars e in
      let all = Vars.union ve sigma.dall in
      {
        cst = cst ;
        dall = all ;
        dvar = sigma.dvar ;
        dcod = sigma.dcod ;
        def = sigma.def ;
        ceq = sigma.ceq ;
        has_closed = sigma.has_closed || Vars.is_empty ve ;
        cache = None ;
      }

  let mem_lit_def l sigma =
    match F.repr l with
    | Fvar x ->
      (try Vmap.find x sigma.def == e_true with Not_found -> false)
    | _ -> false

  let mem_lit l sigma =
    if Tmap.is_empty sigma.cst then mem_lit_def l sigma
    else
      try Tmap.find l sigma.cst == e_true
      with Not_found -> mem_lit_def l sigma

  let add_lit l sigma =
    add_cst l e_true (add_cst (e_not l) e_false sigma)


  (** look for the shape:
          \forall x:integer. (csta <= x /\ x <= cstb) => t1=t2
      and return [Some(csta,cstb)]

          < on integer are always normalized to <=
  *)
  let extract_forall_equality fb =
    begin match F.repr (F.QED.lc_repr fb) with
      | Imply ([la;lb],c) ->
        begin match F.repr c with
          | Eq _ ->
            let order = 0 in (* todo get the order from term *)
            begin match F.repr la, F.repr lb with
              | Leq(a,b), Leq(c,d) ->
                begin
                  match F.repr a, F.repr b, F.repr c, F.repr d with
                  | Bvar(o1,Int), Kint cstb, Kint csta, Bvar(o2,Int) when
                      o1 = order && o2 = order -> Some(csta,cstb)
                  | Kint csta, Bvar(o1,Int), Bvar(o2,Int), Kint cstb when
                      o1 = order && o2 = order -> Some(csta,cstb)
                  | _ -> None
                end
              | _ -> None
            end
          | _ -> None
        end
      | _ -> None
    end

  let is_kint e = match F.repr e with Qed.Logic.Kint _ -> true | _ -> false

  let rec add_pred sigma p = match F.repr p with
    | And ps -> List.fold_left add_pred sigma ps
    | Eq(a,b) ->
      begin
        match F.repr a , F.repr b with
        | Fvar x , _ when not (F.occurs x b) -> add x b sigma
        | _ , Fvar x when not (F.occurs x a) -> add x a sigma
        | _ ->
          match F.is_closed a , F.is_closed b with
          | true , false -> add_cst b a sigma
          | false , true -> add_cst a b sigma
          | true , true ->
            if F.compare a b < 0
            then add_cst b a sigma
            else add_cst a b sigma
          | false , false -> add_lit p sigma
      end
    | Leq(a,b) ->
      if mem_lit (e_leq b a) sigma
      then add_pred sigma (e_eq a b)
      else add_lit p sigma
    | Lt(a,b) ->
      let sigma = if is_kint b then add_pred sigma (e_leq a (e_add b e_one)) else sigma in
      let sigma = if is_kint a then add_pred sigma (e_leq (e_sub a e_one) b) else sigma in
      add_lit p (add_lit (e_leq a b) (add_lit (e_neq a b) sigma))
    | Neq _ | Fun _ | Not _ -> add_lit p sigma
    | Bind (Forall,Int,fb) ->
      let bound = Z.of_int (Wp_parameters.BoundForallUnfolding.get ()) in
      begin match extract_forall_equality fb with
        | Some (csta,cstb) when
            Z.leq csta cstb &&
            Z.leq (Z.sub cstb csta) bound ->
          let rec aux sigma i =
            if Z.lt cstb i then sigma
            else begin
              let eq = F.QED.e_apply p [e_zint i] in
              (* qed should be able to simplify it directly *)
              let sigma = add_pred sigma eq in
              aux sigma (Z.succ i)
            end
          in
          aux sigma csta
        | _ -> sigma
      end
    | _ -> sigma

  let assume sigma p = add_pred sigma (F.e_prop p)

  (* --- Pretty --- *)

  module Xmap = Map.Make(Var)

  let pretty title fmt sigma =
    let def = Vmap.fold Xmap.add sigma.def Xmap.empty in
    begin
      Format.fprintf fmt "@[<hv 0>@[<hv 2>%s {" title ;
      Format.fprintf fmt "@ @[vars: %a;@]" F.pp_vars sigma.dall ;
      Xmap.iter
        (fun x e ->
           Format.fprintf fmt "@ @[%a := %a ;@]"
             F.pp_term (F.e_var x) F.pp_term e
        ) def ;
      Tmap.iter
        (fun e m ->
           Format.fprintf fmt "@ C @[%a := %a ;@]"
             F.pp_term e F.pp_term m
        ) sigma.cst ;
      Format.fprintf fmt "@ @]}@]" ;
    end

end

(* -------------------------------------------------------------------------- *)
(* --- Definition Extractions                                             --- *)
(* -------------------------------------------------------------------------- *)

module Defs =
struct
  type t = Tset.t Vmap.t

  let empty = Vmap.empty
  let merge = Vmap.union (fun _ -> Tset.union)

  let add_def (w : t ref) x e =
    let es = try Vmap.find x !w with Not_found -> Tset.empty in
    w := Vmap.add x (Tset.add e es) !w

  let rec diff s y = function
    | [] -> s
    | e::es ->
      match F.repr e with
      | Fvar x when x==y -> diff s y es
      | _ -> diff (e_opp e :: s) y es

  let add_linear w x pos neg =
    add_def w x (e_sum (diff pos x neg))

  let terms e = match F.repr e with Add es -> es | _ -> [e]
  let rec atoms = function
    | [] -> []
    | e::es ->
      match F.repr e with
      | Fvar x -> x :: atoms es
      | _ -> atoms es

  let rec defs w p =
    match F.repr p with
    | And ps -> List.iter (defs w) ps
    | Eq(a,b) -> defs_eq w a b
    | Not p ->
      begin
        match F.repr p with
        | Fvar x -> add_def w x e_false
        | _ -> ()
      end
    | Fvar x -> add_def w x e_true
    | _ -> ()

  and defs_affine w a b =
    let ta = terms a in
    let tb = terms b in
    let xa = atoms ta in
    let yb = atoms tb in
    begin
      List.iter (fun x -> add_linear w x tb ta) xa ;
      List.iter (fun y -> add_linear w y ta tb) yb ;
    end

  and defs_eq w a b =
    match F.repr a , F.repr b with
    | Add _ , _ | _ , Add _ -> defs_affine w a b
    | Fvar x , Fvar y -> add_def w x b ; add_def w y a
    | Fvar x , _ -> add_def w x b
    | _ , Fvar y -> add_def w y a
    | _ -> ()

  let extract p =
    let w = ref empty in
    defs w (F.e_prop p) ; !w

  let add w p = defs w (F.e_prop p)

  let domain d =
    Vmap.fold (fun x _ xs -> Vars.add x xs) d Vars.empty

end

(* -------------------------------------------------------------------------- *)
(* --- Substitution Extraction                                            --- *)
(* -------------------------------------------------------------------------- *)

module XS = Set.Make(Var)

let elements xs = Vars.fold XS.add xs XS.empty
let iter f xs = XS.iter f (elements xs)

let rec extract defs sref cycle x =
  if not (Vars.mem x cycle) && not (Subst.mem x !sref) then
    try
      let cycle = Vars.add x cycle in
      let ds = Vmap.find x defs in (* if no defs, exit early *)
      let ys = ref [] in (* variables equal to x *)
      let es = ref [] in (* possible definitions *)
      let rs = ref [] in (* sigma definitions *)
      Tset.iter
        (fun e ->
           if not (occurs cycle e) then
             match F.repr e with
             | Fvar y ->
               begin
                 try let d = Subst.find y !sref in rs := d :: !rs
                 with Not_found -> ys := y :: !ys
               end
             | _ -> es := e :: !es
        ) ds ;
      (* Now choose the represent of x and the dependencies *)
      let select d = sref := Subst.add x d !sref ; d , F.vars d in
      let ceq , depends =
        match List.sort F.compare !rs with
        | r :: _ -> select r
        | [] -> match List.sort F.compare !es with
          | e :: _ -> select e
          | [] -> e_var x , Vars.empty
      in
      List.iter (fun y -> sref := Subst.add y ceq !sref) !ys ;
      iter (extract defs sref cycle) depends
    with Not_found -> ()

let bind sigma defs xs =
  let sref = ref sigma in
  iter (extract defs sref Vars.empty) xs ;
  !sref

let get_class sigma xs x =
  List.sort Var.compare
    (List.filter (fun y -> Vars.mem y xs) (Subst.class_of sigma x))

let rec add_eq ps y = function
  | z::zs -> add_eq (p_equal (e_var y) (e_var z) :: ps) y zs
  | [] -> ps

let add_equals ys ps =
  match ys with [] -> ps | y::ys -> add_eq ps y ys

let add_definitions sigma defs xs ps =
  let xs = Vars.filter (fun x -> Vmap.mem x defs) xs in
  Vars.fold
    (fun x ps ->
       let ps = add_equals (get_class sigma xs x) ps in
       try F.p_equal (e_var x) (Subst.find x sigma) :: ps
       with Not_found -> ps
    ) xs ps

(* -------------------------------------------------------------------------- *)
(* --- Split-Cases                                                        --- *)
(* -------------------------------------------------------------------------- *)

module Split =
struct

  type occur = int F.Tmap.t ref

  let create () = ref Tmap.empty

  let literal m p =
    try
      let n = Tmap.find p !m in
      m := Tmap.add p (succ n) !m
    with Not_found ->
      m := Tmap.add p 1 !m

  let rec iter_term f p =
    match F.repr p with
    | And ps | Or ps -> List.iter (iter_term f) ps
    | Imply(hs,p) -> List.iter (iter_term f) (p::hs)
    | Not p -> iter_term f p
    | If(p,a,b) -> iter_term f p ; iter_term f a ; iter_term f b
    | Eq(a,b) when F.is_closed a || F.is_closed b -> f p
    | Neq(a,b) when F.is_closed a || F.is_closed b -> f (e_not p)
    | Fun _ | Leq _ -> f p
    | Lt _ -> f (e_not p)
    | _ -> ()

  let iter_pred f p = iter_term (fun t -> f (F.p_bool t)) (F.e_prop p)

  let add m p = iter_term (literal m) (F.e_prop p)

  let select m =
    let compare (c1,n1) (c2,n2) =
      (* most often first *)
      if n1 < n2 then 1 else
      if n1 > n2 then (-1) else
        F.comparep c1 c2
    in
    List.sort compare (Tmap.fold (fun c n s -> (F.p_bool c,n)::s) !m [])

end

(* -------------------------------------------------------------------------- *)
