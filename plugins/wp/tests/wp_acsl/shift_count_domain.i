/* run.config
   OPT:
*/

/* run.config_qualif
   OPT: -wp-prover qed
*/

/* Constant-base shift comparisons require a proven nonnegative operator input.
   Masking establishes that domain for the simplifier; a solver-discovered
   premise does not. The unconstrained case must retain the domain condition
   instead of using the comparison rule without it. */

/*@ assigns \nothing;
  @ ensures positive_base: (1 << (count & 63)) != 0;
  @ ensures negative_base: (-1 << (count & 63)) != 0;
  @ ensures zero_base: (0 << (count & 63)) == 0;
  @*/
void nonnegative_count(long long count)
{
  (void)count;
}

/*@ assigns \nothing;
  @ ensures unconstrained_shift: (1 << count) != 0;
  @*/
void unknown_count(long long count)
{
  (void)count;
}
