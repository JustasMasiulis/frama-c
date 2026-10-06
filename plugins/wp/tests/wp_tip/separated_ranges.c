/* run.config
   OPT: -wp-prover tip -wp-script dry -wp-cache rebuild -wp-no-split -wp-rte -rte-initialized @all -wp-prop separated_left,separated_right,separated_invalid,separated_empty,separated_empty_invalid
*/

/* run.config_qualif
   OPT: -wp-prover tip -wp-script dry -wp-cache rebuild -wp-no-split -wp-rte -rte-initialized @all -wp-prop separated_left,separated_right,separated_invalid,separated_empty,separated_empty_invalid
*/

/* Separated parent ranges also separate their bounded two-cell subranges.
   Distinct symbolic bases keep the range predicate visible to the tactic.
   Overlap requires neither ordering; negating their conjunction would also
   admit separated same-base ranges into the overlapping case. */

/*@
  \wp::strategy separation_solver: \prover("qed");
  \wp::strategy separation_children: \prover("qed", "cvc5", 3);
  \wp::strategy separation_cases:
    \tactic("Wp.separated", \ingoal(separated((..))),
      \children(separation_children)), separation_solver;
  \wp::proof separation_cases: separated_left, separated_right, separated_invalid,
    separated_empty, separated_empty_invalid;
*/

/*@
  requires \valid_read(first + (0 .. 3)) && \valid_read(second + (0 .. 3));
  requires \separated(first + (0 .. 3), second + (0 .. 3));
  requires index < 3 && other < 3;
  assigns \nothing;
  ensures separated_left: \separated(first + (index .. index + 1), second + (other .. other + 1));
  ensures separated_right: \separated(second + (other .. other + 1), first + (index .. index + 1));
*/
void separated_cells(const unsigned* first, const unsigned* second,
                     unsigned index, unsigned other) {
  (void)first;
  (void)second;
  (void)index;
  (void)other;
}

/*@
  requires \valid_read(first + (0 .. 3)) && \valid_read(second + (0 .. 3));
  requires index < 3;
  assigns \nothing;
  ensures separated_invalid: \separated(first + (index .. index + 1), second + (index .. index + 1));
*/
void coincident_cells(const unsigned* first, const unsigned* second, unsigned index) {
  // These admitted ranges coincide when first == second.
  (void)first;
  (void)second;
  (void)index;
}

/* A symbolic empty range is separated even inside a nonempty parent range. */
/*@
  requires \valid_read(cells + (0 .. 3));
  requires length <= 2;
  assigns \nothing;
  ensures separated_empty:
    \separated(cells + (1 .. length), cells + (0 .. 3)) <==> length == 0;
*/
void empty_cells(const unsigned* cells, unsigned length) {
  (void)cells;
  (void)length;
}

/* Length zero is admitted, so these ranges need not overlap. */
/*@
  requires \valid_read(cells + (0 .. 3));
  requires length <= 2;
  assigns \nothing;
  ensures separated_empty_invalid:
    !\separated(cells + (1 .. length), cells + (0 .. 3));
*/
void empty_cells_invalid(const unsigned* cells, unsigned length) {
  (void)cells;
  (void)length;
}
