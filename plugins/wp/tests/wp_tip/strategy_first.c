/* run.config
   OPT: -wp-prover tip,alt-ergo -wp-strategy default_unfold -wp-script dry -wp-no-split -wp-cache rebuild -wp-par 1
*/

/* run.config_qualif
   OPT: -wp-prover tip,alt-ergo -wp-strategy default_unfold -wp-script dry -wp-no-split -wp-cache rebuild -wp-par 1
*/

/* Strategy-first dispatch with -wp-prover tip,alt-ergo:
   - Explicit \wp::proof hints run before auto provers at both root and children
     carrying \child/\children hints, falling back to auto provers only when a
     local/root strategy fails to close the node.
   - Global -wp-strategy defaults stay behind auto provers for unhinted goals.
   - Exact \vc(...) hints keep strict non-fallback semantics on hinted children. */

/*@
  predicate inner_ok(integer x) = x == 0;
  predicate outer_ok(integer x) = inner_ok(x);
  predicate inner_false(integer x) = x == 1;
  predicate outer_false(integer x) = inner_false(x);
  predicate arith_ok(integer x, integer y) =
    (x + y <= 10 && x - y <= 2) ==> x <= 6;
  predicate outer_arith(integer x, integer y) = arith_ok(x, y);

  \wp::strategy qed_only: \prover("qed");

  \wp::strategy unfold_inner:
    \tactic("Wp.unfold", \ingoal(\any(P_inner_ok(_), P_inner_false(_))),
      \children(qed_only));

  \wp::strategy unfold_outer:
    \tactic("Wp.unfold", \ingoal(\any(P_outer_ok(_), P_outer_false(_))),
      \children(unfold_inner));

  \wp::strategy unfold_arith:
    \tactic("Wp.unfold", \ingoal(P_arith_ok(_, _)), \children(qed_only));

  \wp::strategy unfold_arith_open:
    \tactic("Wp.unfold", \ingoal(P_arith_ok(_, _)));

  \wp::strategy unmatched_strat:
    \tactic("Wp.unfold", \ingoal(P_inner_false(_)), \children(qed_only));

  \wp::strategy default_unfold:
    \tactic("Wp.unfold", \ingoal(P_outer_arith(_, _)), \children(qed_only));

  \wp::proof unfold_outer: root_and_child_first, unprovable_strategy_first;
  \wp::proof unfold_arith: leaf_auto_fallback;
  \wp::proof unmatched_strat: root_fallback_unmatched;
  \wp::proof unfold_arith:
    \vc("typed_exact_vc_no_fallback_ensures_exact_vc_no_fallback");
  \wp::proof unfold_arith_open:
    \vc("typed_exact_vc_unhinted_child_ensures_exact_vc_unhinted_child");
*/

/* Root and intermediate child both run strategy tactics before Alt-Ergo,
   closing purely by Tactics 2 + Qed without invoking Alt-Ergo. */
/*@ requires x == 0;
    assigns \nothing;
    ensures root_and_child_first: outer_ok(x); */
void root_and_child_first(int x) { (void)x; }

/* Strategy unfolds at root; leaf's qed_only fails and falls back to Alt-Ergo. */
/*@ assigns \nothing;
    ensures leaf_auto_fallback: arith_ok(x, y); */
void leaf_auto_fallback(int x, int y) { (void)x; (void)y; }

/* Strategy does not match at root; falls back to Alt-Ergo directly. */
/*@ assigns \nothing;
    ensures root_fallback_unmatched: arith_ok(x, y); */
void root_fallback_unmatched(int x, int y) { (void)x; (void)y; }

/* No \wp::proof hint: global -wp-strategy default_unfold waits behind Alt-Ergo. */
/*@ assigns \nothing;
    ensures default_first: outer_arith(x, y); */
void default_strategy_not_first(int x, int y) { (void)x; (void)y; }

/* Unprovable goal with \wp::proof: no Alt-Ergo call at root or intermediate node;
   Alt-Ergo runs only at the leaf after qed_only fails. */
/*@ requires x == 0;
    assigns \nothing;
    ensures unprovable_strategy_first: outer_false(x); */
void unprovable_strategy_first(int x) { (void)x; }

/* Exact \vc(...) hint with \children(qed_only): must NOT fall back to Alt-Ergo. */
/*@ assigns \nothing;
    ensures exact_vc_no_fallback: arith_ok(x, y); */
void exact_vc_no_fallback(int x, int y) { (void)x; (void)y; }

/* Exact \vc(...) hint without \children: unhinted child still runs auto (Alt-Ergo). */
/*@ assigns \nothing;
    ensures exact_vc_unhinted_child: arith_ok(x, y); */
void exact_vc_unhinted_child(int x, int y) { (void)x; (void)y; }
