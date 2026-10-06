/* run.config
   OPT:
*/

/* run.config_qualif
   OPT: -wp-prover qed
*/

/* The invalid_* postconditions must remain unproved. These shifts are
   mathematical integer operations, including the negative and zero bases.
   Masked counts expose their nonnegativity to the simplifier. */

/*@ requires value == 0;
  @ assigns \nothing;
  @ ensures equal: (value << 1) == (value << 2);
  @ ensures ordered: (value << 2) <= (value << 1);
  @ ensures invalid_different: (value << 1) != (value << 2);
  @ ensures invalid_strict: (value << 1) < (value << 2);
  @*/
void zero_base(unsigned value)
{
  (void)value;
}

/*@ assigns \nothing;
  @ ensures equality: ((value << (p & 63)) == (value << (q & 63))) <==>
  @   (value == 0 || (p & 63) == (q & 63));
  @ ensures equal_counts: ((value << (p & 63)) == (other << (p & 63))) <==>
  @   (value == other);
  @ ensures ordered_counts: ((value << (p & 63)) <= (other << (p & 63))) <==>
  @   (value <= other);
  @*/
void signed_base(int value, int other, unsigned p, unsigned q)
{
  (void)value; (void)other; (void)p; (void)q;
}

/*@ assigns \nothing;
  @ ensures equality:
  @   (((value & 1) << (p & 63)) == ((value & 1) << (q & 63))) <==>
  @   ((value & 1) == 0 || (p & 63) == (q & 63));
  @ ensures order: (((value & 1) << (p & 63)) <= ((value & 1) << (q & 63))) <==>
  @   ((value & 1) == 0 || (p & 63) <= (q & 63));
  @ ensures strict_order:
  @   (((value & 1) << (p & 63)) < ((value & 1) << (q & 63))) <==>
  @   ((value & 1) != 0 && (p & 63) < (q & 63));
  @ ensures invalid_different: ((value & 1) << 1) != ((value & 1) << 2);
  @ ensures invalid_strict: ((value & 1) << 1) < ((value & 1) << 2);
  @*/
void masked_base(unsigned value, unsigned p, unsigned q)
{
  (void)value; (void)p; (void)q;
}

/*@ assigns \nothing;
  @ ensures positive: ((3 << (p & 63)) <= (3 << (q & 63))) <==>
  @   ((p & 63) <= (q & 63));
  @ ensures positive_strict: ((3 << (p & 63)) < (3 << (q & 63))) <==>
  @   ((p & 63) < (q & 63));
  @ ensures negative: ((-3 << (p & 63)) <= (-3 << (q & 63))) <==>
  @   ((q & 63) <= (p & 63));
  @ ensures negative_strict: ((-3 << (p & 63)) < (-3 << (q & 63))) <==>
  @   ((q & 63) < (p & 63));
  @ ensures negative_equal: ((-3 << (p & 63)) == (-3 << (q & 63))) <==>
  @   ((p & 63) == (q & 63));
  @*/
void nonzero_base(unsigned p, unsigned q)
{
  (void)p; (void)q;
}

/* x | 1 is nonzero, yet negative for x == -1: (-1 << 0) <= (-1 << 1) is
   false while 0 <= 1 is true. */

/*@ assigns \nothing;
  @ ensures equality: (((x | 1) << (p & 63)) == ((x | 1) << (q & 63))) <==>
  @   ((p & 63) == (q & 63));
  @ ensures invalid_order:
  @   (((x | 1) << (p & 63)) <= ((x | 1) << (q & 63))) <==>
  @   ((p & 63) <= (q & 63));
  @*/
void signed_nonzero_base(int x, unsigned p, unsigned q)
{
  (void)x; (void)p; (void)q;
}
