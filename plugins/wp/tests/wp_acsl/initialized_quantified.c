/* run.config
   OPT: -wp -wp-rte -wp-split -wp-model Typed+nocast -wp-prover qed,z3,cvc5,alt-ergo -wp-timeout 3 -wp-par 1 -wp-cache rebuild -rte-initialized @all -wp-smoke-tests
*/

/* run.config_qualif
   OPT: -wp -wp-rte -wp-split -wp-model Typed+nocast -wp-prover qed,z3,cvc5,alt-ergo -wp-timeout 3 -wp-par 1 -wp-cache rebuild -rte-initialized @all -wp-smoke-tests
*/

/* The negative assertions deliberately remain unproved. */

/*@
  predicate borrowed(int* cells, integer index);
  predicate related(int* cells, integer left, integer right);
*/

/*@
  requires 0 < count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer j; 0 <= j < count ==>
    \initialized(cells + j) && cells[j] == 7;
  assigns \nothing;
*/
void quantified_values(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert value_preserved: cells[index] == 7; */
  /*@ assert value_invalid: cells[index] != 7; */
}

/*@
  requires 2 <= count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer i; 0 <= i < count ==>
    \exists integer j; 0 <= j < count && i != j &&
      \initialized(cells + j) && related(cells, i, j);
  assigns \nothing;
*/
void forall_exists(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert off_diagonal_preserved: \exists integer j;
    0 <= j < count && index != j && related(cells, index, j); */
  /*@ assert diagonal_invalid: related(cells, index, index); */
  /*@ assert off_diagonal_invalid: \forall integer j;
    0 <= j < count ==> !related(cells, index, j); */
}

/*@
  requires 0 < count <= 4;
  requires \valid_read(cells + (0 .. count - 1));
  requires \exists integer i; 0 <= i < count && \initialized(cells + i) &&
    (\forall integer j; 0 <= j < count ==> related(cells, i, j));
  assigns \nothing;
*/
void exists_forall(int* cells, unsigned count) {
  (void)cells; (void)count;
  /*@ assert row_preserved: \exists integer i; 0 <= i < count &&
    (\forall integer j; 0 <= j < count ==> related(cells, i, j)); */
  /*@ assert row_invalid: \forall integer i; 0 <= i < count ==>
    (\exists integer j; 0 <= j < count && !related(cells, i, j)); */
}

/*@
  requires 0 < count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer j; 0 <= j < count ==>
    \initialized(cells + j) && related(cells, index, j);
  assigns \nothing;
*/
void free_variable(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert free_preserved: related(cells, index, index); */
  /*@ assert free_invalid: !related(cells, index, index); */
}

/*@
  requires \valid_read(cells);
  requires \initialized(cells) ==> borrowed(cells, 0);
  assigns \nothing;
*/
void initialized_antecedent(int* cells) {
  (void)cells;
  /*@ assert initialized_antecedent_invalid: borrowed(cells, 0); */
}

/*@
  requires \valid_read(cells);
  requires !\initialized(cells) ==> borrowed(cells, 0);
  assigns \nothing;
*/
void uninitialized_antecedent(int* cells) {
  (void)cells;
  /*@ assert uninitialized_antecedent_invalid: borrowed(cells, 0); */
}

/*@
  requires \valid_read(cells);
  requires !(\initialized(cells) && !borrowed(cells, 0));
  assigns \nothing;
*/
void negated_mixed(int* cells) {
  (void)cells;
  /*@ assert negated_mixed_invalid: borrowed(cells, 0); */
}

/*@
  requires \valid_read(cells);
  requires !(\initialized(cells) && borrowed(cells, 0));
  assigns \nothing;
*/
void negated_mixed_opposite(int* cells) {
  (void)cells;
  /*@ assert negated_mixed_opposite_invalid: !borrowed(cells, 0); */
}

/*@
  requires \valid_read(cells);
  requires !\initialized(cells) && borrowed(cells, 0);
  assigns \nothing;
*/
void negative_initialized_conjunct(int* cells) {
  (void)cells;
  /*@ assert negative_init_preserved: borrowed(cells, 0); */
  /*@ assert negative_init_invalid: !borrowed(cells, 0); */
}

/*@
  requires 0 < count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer j; 0 <= j < count ==> \initialized(cells + j);
  assigns \nothing;
*/
void only_initialized(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert only_initialized_invalid: borrowed(cells, index); */
}

/*@
  requires 0 < count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer j; 0 <= j < count && \initialized(cells + j) ==>
    borrowed(cells, j);
  assigns \nothing;
*/
void quantified_initialized_antecedent(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert quantified_antecedent_invalid: borrowed(cells, index); */
}

/*@
  requires 0 < count <= 4 && index < count;
  requires \valid_read(cells + (0 .. count - 1));
  requires \forall integer j; 0 <= j < count ==>
    !(\initialized(cells + j) && !borrowed(cells, j));
  assigns \nothing;
*/
void quantified_negated_mixed(int* cells, unsigned count, unsigned index) {
  (void)cells; (void)count; (void)index;
  /*@ assert quantified_negation_invalid: borrowed(cells, index); */
}
