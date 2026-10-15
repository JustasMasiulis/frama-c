/* run.config
   EXIT: 1
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-cache rebuild -wp-smoke-tests
*/
/* run.config_qualif
   EXIT: 1
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-cache rebuild -wp-smoke-tests
*/

/* Pointer binders use the active memory model's pointer sort. Pointee types
   are erased in that sort; a pattern still has to match the quantified body.
   Wrong-type strategies intentionally have no root solver alternative. */
/*@
  \wp::strategy binder_solver: \prover("qed", "z3", "cvc5", "alt-ergo", 2);
  \wp::strategy binder_smoke: \prover("z3", "cvc5", "alt-ergo", 1);
  \wp::proof binder_smoke: smoke;
  \wp::strategy pointer_instance:
    \tactic("Wp.instance", \ingoal(memory[point]),
      \incontext(hypothesis: (\forall int *cursor; _ ==> memory[cursor])),
      \select(hypothesis), \param("P1", point), \children(binder_solver));
  \wp::proof pointer_instance: pointer_initialized, pointer_false;
  \wp::strategy pointer_as_integer:
    \tactic("Wp.instance", \ingoal(memory[point]),
      \incontext(hypothesis: (\forall integer cursor; _ ==> memory[cursor])),
      \select(hypothesis), \param("P1", point), \children(binder_solver));
  \wp::proof pointer_as_integer: pointer_wrong_type;
  \wp::strategy integer_instance:
    \tactic("Wp.instance", \ingoal(memory[shift_sint32(base, index)]),
      \incontext(hypothesis: (\forall integer cursor; _ ==> memory[shift_sint32(base, cursor)])),
      \select(hypothesis), \param("P1", index), \children(binder_solver));
  \wp::proof integer_instance: integer_initialized;
  \wp::strategy integer_as_pointer:
    \tactic("Wp.instance", \ingoal(memory[shift_sint32(base, index)]),
      \incontext(hypothesis: (\forall int *cursor; _ ==> memory[shift_sint32(base, cursor)])),
      \select(hypothesis), \param("P1", index), \children(binder_solver));
  \wp::proof integer_as_pointer: integer_wrong_type;
*/

/*@
  requires \valid_read(point);
  requires \forall int *cursor; \valid_read(cursor) ==> \initialized(cursor);
  assigns \nothing;
  ensures pointer_initialized: \initialized(point);
*/
void pointer_positive(const int *point) { (void)point; }

/* Same satisfiable inputs, opposite postcondition: it must stay unproved. */
/*@
  requires \valid_read(point);
  requires \forall int *cursor; \valid_read(cursor) ==> \initialized(cursor);
  assigns \nothing;
  ensures pointer_false: !\initialized(point);
*/
void pointer_negative(const int *point) { (void)point; }

/*@
  requires \valid_read(point);
  requires \forall int *cursor; \valid_read(cursor) ==> \initialized(cursor);
  assigns \nothing;
  ensures pointer_wrong_type: \initialized(point);
*/
void pointer_wrong_binder(const int *point) { (void)point; }

/*@
  requires 0 < count <= 1024;
  requires \valid_read(values + (0 .. count - 1));
  requires \forall integer cursor; 0 <= cursor < count ==> \initialized(values + cursor);
  assigns \nothing;
  ensures integer_initialized: \initialized(values + (count - 1));
*/
void integer_positive(const int *values, unsigned count) { (void)values; (void)count; }

/*@
  requires 0 < count <= 1024;
  requires \valid_read(values + (0 .. count - 1));
  requires \forall integer cursor; 0 <= cursor < count ==> \initialized(values + cursor);
  assigns \nothing;
  ensures integer_wrong_type: \initialized(values + (count - 1));
*/
void integer_wrong_binder(const int *values, unsigned count) { (void)values; (void)count; }
