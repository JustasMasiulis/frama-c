/* run.config
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast
*/

/* run.config_qualif
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast -wp-prover qed,cvc5 -wp-timeout 3 -wp-cache rebuild
*/

struct pair { int first; int second; };

/*@ assigns \nothing;
  @ ensures \initialized(&value.second);
  @ ensures \initialized(\at(&value.second, Pre));
  @*/
void initialize_copy(struct pair value)
{
  value.second = 4;
}

/* Post-state initialization of the callee's local copy is unsupported at a
   call site. It must never initialize the caller's original storage. */
/*@ assigns \nothing; */
void original_unchanged(void)
{
  struct pair value;
  value.first = 1;
  initialize_copy(value);
  //@ check invalid_original_second: \initialized(&value.second);
}
