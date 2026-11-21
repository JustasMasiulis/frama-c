/* run.config*
   MODULE: ExactBranch
   CMD: FRAMAC='@frama-c@' sh %{dep:@PTEST_DIR@/exact_vc.sh} @PTEST_FILE@
   OPT:
*/

/* The countermodel has stamped(k) iff k != -1. The establishment VC holds;
   preservation and the negative postcondition do not. No SMT solver needed. */
/*@
  axiomatic Observers {
    predicate stamped(integer k);
    logic integer observed(integer k);
    predicate pair(integer a, integer b);
  }
  predicate certified(integer i) = stamped(i) || i < -100;
  logic integer next_value(integer i) = observed(i) + 1;

  \wp::strategy finish: \prover("qed");
  \wp::strategy use_frame:
    \required("Wp.instance", \ingoal(P_stamped(slot)),
      \incontext(\nth_match(1, h: (\forall integer k; _ ==> P_stamped(k)))),
      \select(h), \param("P1", slot), \children(finish));
  \wp::strategy open_certificate:
    \required("Wp.unfold", \ingoal(P_certified(_)), \children(use_frame));
  \wp::strategy open_first:
    \required("Wp.unfold", \goal(P_pair(left:L_next_value(_), _)),
      \select(left), \children(finish));
  \wp::strategy open_second:
    \required("Wp.unfold", \ingoal(L_next_value(_)), \param("occurrence",2),
      \children(open_first));
  \wp::strategy open_hyp:
    \required("Wp.unfold", \incontext(L_next_value(_)), \children(finish));
  \wp::strategy local_unfold:
    \required("Wp.unfold", \ingoal(L_next_value(_)), \children(open_hyp));
  \wp::proof finish: kept;
  \wp::proof open_certificate: \vc("typed_negative_ensures_wrong");
  \wp::proof open_second: \vc("typed_repeated_ensures_twice");
  \wp::proof local_unfold: \vc("typed_separate_ensures_local");
*/

#if defined(STALE_ID)
/*@ \wp::proof open_certificate: \vc("typed_walk_loop_invariant_kept_old"); */
#elif defined(NO_MATCH)
/*@ \wp::strategy missing: \required("Wp.unfold", \ingoal(L_next_value(_)));
    \wp::proof missing: \vc("typed_walk_loop_invariant_kept_established"); */
#elif defined(AMBIGUOUS)
/*@ \wp::strategy ambiguous: \required("Wp.instance",
      \incontext(h: (\forall integer k; _ ==> P_stamped(k))), \param("P1",0));
    \wp::proof ambiguous: \vc("typed_walk_loop_invariant_kept_established"); */
#elif defined(MISSING_PARAM)
/*@ \wp::strategy no_witness: \required("Wp.instance",
      \incontext(\nth_match(1, h: (\forall integer k; _ ==> P_stamped(k)))));
    \wp::proof no_witness: \vc("typed_walk_loop_invariant_kept_established"); */
#elif defined(OVERSIZE_SHIFT)
/*@ \wp::strategy oversize: \required("Wp.shift", \ingoal(_ << 65));
    \wp::proof oversize: \vc("typed_shift_ensures_large"); */
/*@ assigns \nothing; ensures large: stamped(((integer)i) << 65); */
void shift(int i) {}
#else
/*@ \wp::proof open_certificate: \vc("typed_walk_loop_invariant_kept_established"); */
#endif

/*@ requires \forall integer k; 0 <= k ==> stamped(k);
    requires \forall integer k; 0 == k % 2 ==> stamped(k);
    assigns \nothing; */
void walk(void) {
  int i = 0;
  /*@ loop invariant kept: certified(i);
      loop assigns i; */
  while (i == 0) i = -1;
}

/*@ requires \forall integer k; 0 <= k ==> stamped(k);
    assigns \nothing;
    ensures wrong: certified(i); */
void negative(int i) {}

/* Both arguments share a Qed term. Only the second must change on the first
   step: the child explicitly requires next_value in the first argument. */
/*@ requires pair(observed(i)+1, observed(i)+1);
    assigns \nothing;
    ensures twice: pair(next_value(i), next_value(i)); */
void repeated(int i) {}

/* Identical terms in a hypothesis and goal. A sequent-wide rewrite would
   close this in one step and never exercise the required hypothesis step. */
/*@ requires pair(next_value(i), observed(i)+1);
    assigns \nothing;
    ensures local: pair(observed(i)+1, next_value(i)); */
void separate(int i) {}
