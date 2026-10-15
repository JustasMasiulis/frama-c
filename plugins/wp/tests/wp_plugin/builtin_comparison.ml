open Frama_c_kernel
open Wp

module F = Lang.F

let application name =
  let symbol = Lang.generated_f ~context:false ~result:Qed.Logic.Int
      ~params:[Qed.Logic.Int] "comparison_%s" name in
  symbol, F.e_fun symbol [F.e_int 7]

let has_head symbol term =
  match F.repr term with
  | Qed.Logic.Fun (head, [_]) -> Lang.Fun.equal symbol head
  | _ -> false

let check name expected actual =
  let expected = if expected then F.e_true else F.e_false in
  if not (F.equal expected actual) then
    Kernel.abort "Builtin comparison %s did not simplify to its expected value." name

let equality name operator left value expected =
  let symbol, term = application name in
  F.set_builtin_eq symbol (fun first other ->
      if not (has_head symbol first) then
        Kernel.abort "Equality builtin %s did not receive its recognized head first." name;
      (* This test symbol denotes one. The recursive comparison removes the
         function application, as required by the builtin callback contract. *)
      F.e_eq F.e_one other);
  let other = F.e_int value in
  check name expected (if left then operator term other else operator other term)

let ordering name operator left value expected =
  let symbol, term = application name in
  F.set_builtin_leq symbol (fun first second ->
      (* Unlike equality, ordering callbacks retain the original operand order. *)
      if has_head symbol first then F.e_leq F.e_one second
      else if has_head symbol second then F.e_leq first F.e_one
      else Kernel.abort "Ordering builtin %s lost its recognized head." name);
  let other = F.e_int value in
  check name expected (if left then operator term other else operator other term)

let run () =
  Lang.local (fun () ->
      equality "eq_left_true" F.e_eq true 1 true;
      equality "eq_right_true" F.e_eq false 1 true;
      equality "eq_left_false" F.e_eq true 0 false;
      equality "eq_right_false" F.e_eq false 0 false;
      equality "neq_left_true" F.e_neq true 0 true;
      equality "neq_right_true" F.e_neq false 0 true;
      equality "neq_left_false" F.e_neq true 1 false;
      equality "neq_right_false" F.e_neq false 1 false;
      ordering "leq_left" F.e_leq true 0 false;
      ordering "leq_right" F.e_leq false 0 true;
      ordering "lt_left" F.e_lt true 2 true;
      ordering "lt_right" F.e_lt false 2 false) ();
  Kernel.feedback "Equality builtins receive the recognized head; ordering keeps operand order."

let () = Boot.Main.extend run
