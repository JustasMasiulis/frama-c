open Frama_c_kernel
open Wp
open Lang

let check_terms () =
  let pool = F.pool () in
  let int = Qed.Logic.Int in
  let i = F.fresh pool int in
  let z = F.e_var (F.fresh pool ~basename:"z" int) in
  let src = F.e_int 17 and value = F.e_var i in
  let check n term expected =
    match F.QED.e_replace_nth ~pool ~src ~value n term with
    | Ok actual when F.equal actual expected -> ()
    | _ -> Kernel.abort "Wrong exact replacement at occurrence %d" n in
  check 0 (F.e_const int src) (F.e_const int value);
  (* In the closed sum, the summand with free z precedes the one with a
     bound variable. Opening the binder gives the latter an integer variable
     name which precedes z. Also, the replacement must remain free. *)
  let h = Lang.generated_f ~context:false ~result:int ~params:[int;int]
      "exact_occurrence_h" in
  let term v left right = F.e_lambda [v] (F.e_add
      (F.e_fun h [z;left]) (F.e_fun h [F.e_var v;right])) in
  let j = F.fresh pool int in
  let root = term i src src in
  check 1 root (term j value src);
  check 2 root (term j src value)

let () = Boot.Main.extend check_terms
