/* run.config
   OPT:
*/

/* run.config_qualif
   OPT: -wp-prover qed
*/

/* A nonnegative factor can be zero, so multiplying it by a negative factor
   does not imply a strictly negative product. The invalid_* postconditions
   must remain unproved. XOR retains its sign rule even for a zero operand. */

/*@ assigns \nothing;
  @ ensures invalid_product_sign: 0 <= ~((a & 1) * (~(b & 1)));
  @ ensures invalid_shifted_sign: 0 <= ((~((a & 1) * (~(b & 1)))) >> 1);
  @ ensures xor_sign: 0 <= ~((a & 1) ^ (~(b & 1)));
  @*/
void product_sign(unsigned long long a, unsigned long long b)
{
  (void)a;
  (void)b;
}

/*@ requires a == 0;
  @ assigns \nothing;
  @ ensures product_zero: ~((a & 1) * (~(b & 1))) == -1;
  @ ensures shifted_zero: ((~((a & 1) * (~(b & 1)))) >> 1) == -1;
  @*/
void product_zero(unsigned long long a, unsigned long long b)
{
  (void)a;
  (void)b;
}

/*@ assigns \nothing;
  @ ensures even_negative: 0 <= (((~(a & 1)) * (~(b & 1))) | (c & 1));
  @ ensures odd_negative: 0 <= ~((~(a & 1)) * (~(b & 1)) * (~(c & 1)));
  @ ensures positive_factor: 0 <= ~((1 + (a & 1)) * (~(b & 1)));
  @ ensures invalid_zero_factor:
  @   0 <= ~((a & 1) * (~(b & 1)) * (c & 1));
  @*/
void product_factors(unsigned long long a, unsigned long long b,
                     unsigned long long c)
{
  (void)a;
  (void)b;
  (void)c;
}
