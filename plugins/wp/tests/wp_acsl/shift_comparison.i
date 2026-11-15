/* run.config
   OPT:
*/

/* run.config_qualif
   OPT: -wp-prover qed
*/

/* The invalid_* postconditions must remain unproved, while the matching shift
   values and bounds must be proved. Symbolic operands exercise comparison
   rewriting before the known values are substituted. */

/*@ requires value == 1;
  @ assigns \nothing;
  @ ensures shift_value: \result == 0;
  @ ensures upper_bound: (value >> 1) <= 0;
  @ ensures invalid_positive: (value >> 1) > 0;
  @*/
unsigned long long shift_positive(unsigned long long value)
{
  return value >> 1;
}

/*@ requires value == -3;
  @ assigns \nothing;
  @ ensures shift_value: (value >> 1) == -2;
  @ ensures lower_bound: -2 <= (value >> 1);
  @ ensures upper_bound: (value >> 1) <= -2;
  @ ensures invalid_lower: (value >> 1) < -2;
  @ ensures invalid_upper: (value >> 1) > -2;
  @*/
void shift_negative(long long value)
{
  (void)value;
}

/*@ assigns \nothing;
  @ ensures lower_bound: (b <= (a >> 3)) <==> (8*b <= a);
  @ ensures upper_bound: ((a >> 3) <= b) <==> (a < 8*(b+1));
  @ ensures strict_lower: (b < (a >> 3)) <==> (8*(b+1) <= a);
  @ ensures strict_upper: ((a >> 3) < b) <==> (a < 8*b);
  @ ensures zero_shift: ((a >> 0) <= b) <==> (a <= b);
  @ ensures large_shift: ((a >> 63) <= b) <==>
  @   (a < 9223372036854775808*(b+1));
  @*/
void shift_bounds(long long a, long long b)
{
  (void)a;
  (void)b;
}

/*@ assigns \nothing;
  @ ensures nonnegative: (0 <= (a >> 3)) <==> (0 <= a);
  @ ensures nonpositive: ((a >> 3) <= 0) <==> (a < 8);
  @ ensures negative: ((a >> 3) < 0) <==> (a < 0);
  @ ensures positive: (0 < (a >> 3)) <==> (8 <= a);
  @*/
void shift_zero_bounds(long long a)
{
  (void)a;
}
