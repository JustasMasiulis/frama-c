/* run.config
   OPT: -wp -wp-rte -wp-split -wp-prover tip -wp-auto-depth 24 -wp-strategy compute_solver -wp-timeout 2 -wp-par 1 -wp-smoke-tests
*/

/* run.config_qualif
   OPT: -wp -wp-rte -wp-split -wp-prover tip -wp-auto-depth 24 -wp-strategy compute_solver -wp-timeout 2 -wp-par 1 -wp-smoke-tests
*/

/*@
  predicate same_zero(integer c, integer b) = (c == 0 <==> b == 0);

  \wp::strategy compute_solver: \prover("qed", "z3", "cvc5", "alt-ergo", 2);
  \wp::strategy compute_step:
    \tactic("Wp.compute", \goal(goal), \select(goal), \children(compute_step)), compute_solver;
  \wp::proof compute_step: computed;
  \wp::proof compute_solver: smoke;
*/

/*@
  requires same_zero(c, b);
  assigns \nothing;
*/
void false_conditional(int c, int b) {
  /*@ assert computed: c != 0 ? b == 0 : b != 0; */
}

/*@
  requires same_zero(c, b);
  assigns \nothing;
*/
void true_conditional(int c, int b) {
  /*@ assert computed: c != 0 ? b != 0 : b == 0; */
}

/*@
  requires same_zero(c, b);
  assigns \nothing;
*/
void false_nested(int c, int b, int x) {
  /*@ assert computed: x > 0 && (c != 0 ? b != 0 : b == 0); */
}

/*@
  requires same_zero(c, b);
  requires x > 0;
  assigns \nothing;
*/
void true_nested(int c, int b, int x) {
  /*@ assert computed: x > 0 && (c != 0 ? b != 0 : b == 0); */
}


/*@ logic integer same_int(integer x) = x; */

/*@ assigns \nothing; */
void true_integer(int c) {
  /*@ assert computed: (c != 0 ? 7 : 9) + 1 == same_int(c != 0 ? 8 : 10); */
}

/*@ assigns \nothing; */
void false_integer(int c) {
  /*@ assert computed: (c != 0 ? 7 : 9) + 1 == same_int(c != 0 ? 9 : 11); */
}
