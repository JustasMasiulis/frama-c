/* run.config
   OPT: -wp-prover tip,cvc5 -wp-script dry -wp-no-split -wp-cache rebuild
*/

/* run.config_qualif
   OPT: -wp-prover tip,cvc5 -wp-script dry -wp-no-split -wp-cache rebuild
*/

/* Opening the outer definition introduces free variables in a child goal.
   A subsequent unfolding must choose fresh witnesses that differ from them.
   At value == 0 the witness exists exactly when target == 1, so the false
   implications below have the concrete counterexample target=1, witness=0. */

/*@
  predicate distinct_witness(integer value, integer target) =
    \exists integer witness;
      0 <= witness < 2 && witness <= value && witness != target;

  predicate predicate_correct(integer value) =
    \forall integer target;
      0 <= target < 2 && distinct_witness(value, target) ==> target != value;
  predicate predicate_false(integer value) =
    \forall integer target;
      0 <= target < 2 && distinct_witness(value, target) ==> target == value;

  logic integer witness_function(integer value, integer target) =
    (\exists integer witness;
       0 <= witness < 2 && witness <= value && witness != target) ? 1 : 0;
  predicate function_correct(integer value) =
    \forall integer target;
      0 <= target < 2 && witness_function(value, target) == 1 ==> target != value;
  predicate function_false(integer value) =
    \forall integer target;
      0 <= target < 2 && witness_function(value, target) == 1 ==> target == value;

  predicate deeper_correct(integer value) =
    \forall integer target, other;
      0 <= target < 2 && 0 <= other < 2 &&
      distinct_witness(value, target) && distinct_witness(value, other) ==>
      target != value && other != value;
  predicate deeper_false(integer value) =
    \forall integer target, other;
      0 <= target < 2 && 0 <= other < 2 &&
      distinct_witness(value, target) && distinct_witness(value, other) ==>
      target == value && other == value;

  logic integer recursive_witness(integer value, integer target, integer fuel) =
    fuel <= 0 ? 0 : distinct_witness(value, target) ? 1 :
      recursive_witness(value, target, fuel - 1);
  predicate recursive_correct(integer value) =
    \forall integer target;
      0 <= target < 2 && recursive_witness(value, target, 2) == 1 ==>
      target != value;
  predicate recursive_false(integer value) =
    \forall integer target;
      0 <= target < 2 && recursive_witness(value, target, 2) == 1 ==>
      target == value;

  predicate labeled_witness{L}(int *value, integer target) =
    \exists integer witness;
      0 <= witness < 2 && witness <= *value && witness != target;
  predicate labeled_correct{L}(int *value) =
    \forall integer target;
      0 <= target < 2 && labeled_witness{L}(value, target) ==> target != *value;
  predicate labeled_false{L}(int *value) =
    \forall integer target;
      0 <= target < 2 && labeled_witness{L}(value, target) ==> target == *value;
*/

/*@
  \wp::strategy freshness_solver: \prover("qed", "cvc5", 3);
  \wp::strategy freshness_context:
    \tactic("Wp.unfold", \incontext(P_distinct_witness((..))),
      \children(freshness_context)),
    \tactic("Wp.unfold", \incontext(L_witness_function((..))),
      \children(freshness_context)),
    \tactic("Wp.unfold", \incontext(L_recursive_witness((..))),
      \children(freshness_context)),
    \tactic("Wp.unfold", \incontext(P_labeled_witness((..))),
      \children(freshness_context)), freshness_solver;
  \wp::strategy freshness_outer:
    \tactic("Wp.unfold", \ingoal(\any(
      P_predicate_correct((..)), P_predicate_false((..)),
      P_function_correct((..)), P_function_false((..)),
      P_deeper_correct((..)), P_deeper_false((..)),
      P_recursive_correct((..)), P_recursive_false((..)),
      P_labeled_correct((..)), P_labeled_false((..)))),
      \children(freshness_context));
  \wp::proof freshness_outer:
    predicate_positive, predicate_negative,
    function_positive, function_negative,
    deeper_positive, deeper_negative,
    recursive_positive, recursive_negative,
    labeled_positive, labeled_negative;
*/

/*@ requires value == 0; assigns \nothing;
    ensures predicate_positive: predicate_correct(value); */
void predicate_positive(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures predicate_negative: predicate_false(value); */
void predicate_negative(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures function_positive: function_correct(value); */
void function_positive(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures function_negative: function_false(value); */
void function_negative(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures deeper_positive: deeper_correct(value); */
void deeper_positive(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures deeper_negative: deeper_false(value); */
void deeper_negative(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures recursive_positive: recursive_correct(value); */
void recursive_positive(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures recursive_negative: recursive_false(value); */
void recursive_negative(int value) {}

/*@ requires \valid(value) && \initialized(value) && *value == 0;
    assigns *value;
    ensures labeled_positive: labeled_correct{Pre}(value); */
void labeled_positive(int *value) { *value = 1; }

/*@ requires \valid(value) && \initialized(value) && *value == 0;
    assigns *value;
    ensures labeled_negative: labeled_false{Pre}(value); */
void labeled_negative(int *value) { *value = 1; }

/* The shared empty letification substitution also reaches later goals with
   different free variables. These plain contracts exercise that path without
   using any tactical unfolding. The OR keeps the witness below the top level. */
/*@ requires value == 0; assigns \nothing;
    ensures inline_positive: \forall integer target;
      0 <= target < 2 && (target == 0 ||
        (\exists integer witness; 0 <= witness < 2 &&
          witness <= value && witness != target)) ==>
        (\exists integer found; 0 <= found < 2 && found != target); */
void inline_positive(int value) {}

/*@ requires value == 0; assigns \nothing;
    ensures inline_negative: \forall integer target;
      0 <= target < 2 && (target == 0 ||
        (\exists integer witness; 0 <= witness < 2 &&
          witness <= value && witness != target)) ==> target == value; */
void inline_negative(int value) {}

/*@ \wp::proof freshness_solver: inline_positive; */
