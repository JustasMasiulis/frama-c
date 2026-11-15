open Frama_c_kernel
open Wp

let predicate () =
  let pool = Lang.F.pool () in
  let target = Lang.F.fresh pool Qed.Logic.Int in
  let witness = Lang.F.fresh pool Qed.Logic.Int in
  let x = Lang.F.e_var target in
  let w = Lang.F.e_var witness in
  Lang.F.p_exists [witness]
    (Lang.F.p_conj [Lang.F.p_leq Lang.F.e_zero w;
                   Lang.F.p_leq w Lang.F.e_zero;
                   Lang.F.p_neq w x])

let check_ground_codomain () =
  let ground = Lang.local Letify.Ground.top () in
  let pool = Lang.F.pool () in
  let domain = Lang.F.fresh pool Qed.Logic.Int in
  let codomain = Lang.F.fresh pool Qed.Logic.Int in
  let witness = Lang.F.fresh pool Qed.Logic.Int in
  let x = Lang.F.e_var domain in
  let y = Lang.F.e_var codomain in
  let w = Lang.F.e_var witness in
  let f = Lang.generated_f ~context:false ~result:Qed.Logic.Int
      ~params:[Qed.Logic.Int] "ground_pool_function" in
  let application = Lang.F.e_fun f [x] in
  let assumption = Lang.F.p_equal application y in
  Lang.local ~vars:(Lang.F.varsp assumption) (fun () ->
      ignore (Letify.Ground.forward ground assumption)) ();
  let existential t = Lang.F.p_exists [witness]
      (Lang.F.p_conj [Lang.F.p_leq Lang.F.e_zero w;
                     Lang.F.p_leq w Lang.F.e_zero;
                     Lang.F.p_neq w t]) in
  let original = existential application in
  let expected = existential y in
  let actual = Lang.local ~vars:(Lang.F.varsp original)
      (Letify.Ground.p_apply ground) original in
  if not (Lang.F.eqp expected actual) then
    Kernel.abort "Ground substitution captured a later codomain variable."

let run () =
  (* Capture each helper before its later target variables exist. Even an
     identity substitution opens binders, so its pool must learn those targets. *)
  let identity _ = raise Not_found in
  let term_subst = Lang.local (fun () -> Lang.e_subst identity) () in
  let pred_subst = Lang.local (fun () -> Lang.p_subst identity) () in
  let ground = Lang.local Letify.Ground.top () in
  let ground_term = Letify.Ground.e_apply ground in
  let ground_pred = Letify.Ground.p_apply ground in
  Lang.local (fun () ->
      ignore (Letify.Subst.p_apply Letify.Subst.empty Lang.F.p_true)) ();
  let failures = ref [] in
  let reject name =
    if not (List.mem name !failures) then failures := name :: !failures
  in
  let check p name transform =
    let vars = Lang.F.varsp p in
    let result = Lang.local ~vars transform p in
    if not (Lang.F.eqp p result) then reject name
  in
  let captured_ground_term p = Lang.F.p_bool (ground_term (Lang.F.e_prop p)) in
  let check_helpers p =
    check p "Lang.e_subst" (fun p -> Lang.F.p_bool (term_subst (Lang.F.e_prop p)));
    check p "Lang.p_subst" pred_subst;
    check p "Ground.e_apply" captured_ground_term;
    check p "Ground.p_apply" ground_pred;
    check p "Subst.e_apply" (fun p ->
        Lang.F.p_bool (Letify.Subst.e_apply Letify.Subst.empty (Lang.F.e_prop p)));
    check p "Subst.p_apply" (Letify.Subst.p_apply Letify.Subst.empty)
  in
  let p = predicate () in
  check_helpers p;
  check_helpers (predicate ());
  (* Ground callbacks retain the environment at capture time. A later forward
     assumption belongs to new callbacks, while the captured copies stay empty. *)
  Lang.local ~vars:(Lang.F.varsp p) (fun () ->
      ignore (Letify.Ground.forward ground p)) ();
  check p "Ground.e_apply snapshot" captured_ground_term;
  check p "Ground.p_apply snapshot" ground_pred;
  Lang.local ~vars:(Lang.F.varsp p) (fun () ->
      if not (Lang.F.eqp (Letify.Ground.p_apply ground p) Lang.F.p_true) then
        reject "Ground.forward") ();
  if !failures <> [] then
    Kernel.abort "Substitution pools lost target variables in %s."
      (String.concat ", " (List.rev !failures));
  (* The codomain can contain free variables omitted from the later target.
     Forward assumptions must reserve those variables in the original pool. *)
  check_ground_codomain ();
  Kernel.feedback "Captured substitutions preserve later target variables."

let () = Boot.Main.extend run
