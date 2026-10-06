/* run.config
   OPT: -wp-prover tip -wp-script dry -wp-cache rebuild -wp-no-split -wp-rte -rte-initialized @all -wp-prop included_length,included_invalid
*/

/* run.config_qualif
   OPT: -wp-prover tip -wp-script dry -wp-cache rebuild -wp-no-split -wp-rte -rte-initialized @all -wp-prop included_length,included_invalid
*/

/* A nonempty range cannot be included in an empty container. Keep its length
   symbolic so the inclusion tactic must handle negative and positive values. */
/*@
  \wp::strategy inclusion_solver: \prover("qed");
  \wp::strategy inclusion_children: \prover("qed", "cvc5", 3);
  \wp::strategy inclusion_range:
    \tactic("Wp.valid", \ingoal(included((..))),
      \children(inclusion_children)), inclusion_solver;
  \wp::proof inclusion_range: included_length, included_invalid;
*/

/*@
  requires \valid_read(cells + (0 .. 3));
  requires -1 <= length <= 3;
  assigns \nothing;
  ensures included_length:
    \subset(cells + (1 .. 1), cells + (0 .. length - 1)) <==> length >= 2;
*/
void included_cell(const unsigned* cells, int length) {
  (void)cells;
  (void)length;
}

/* Length -1 is admitted. Implication in place of the required conjunction
   would incorrectly include the nonempty cell for that empty container. */
/*@
  requires \valid_read(cells + (0 .. 3));
  requires -1 <= length <= 3;
  assigns \nothing;
  ensures included_invalid:
    \subset(cells + (1 .. 1), cells + (0 .. length - 1)) <==>
      (length < 0 || length >= 2);
*/
void included_cell_invalid(const unsigned* cells, int length) {
  (void)cells;
  (void)length;
}
