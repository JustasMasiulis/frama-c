/* run.config
   DONTRUN:
*/

/* run.config_qualif
   OPT: -wp-prover tip,alt-ergo -wp-timeout 3 -wp-script dry
*/

/*@ strategy Bits64:
  @   \tactic("Wp.bitwised", \goal(a == b),
  @           \param("Wp.bitwised.range", 64), \children(BitProver));
  @ strategy BitProver: \prover("Alt-Ergo");
  @*/

/*@ requires \forall integer k; 0 <= k < 64 ==>
  @   (a & (1 << k)) == (b & (1 << k));
  @ assigns \nothing;
  @ ensures same_bits: a == b;
  @*/
void equal_bits(unsigned long long a, unsigned long long b)
{
  (void)a; (void)b;
}

//@ proof Bits64: same_bits;

/*@ requires a < 4611686018427387904;
  @ requires b == a + 4611686018427387904;
  @ assigns \nothing;
  @ ensures invalid_bit_62: a == b;
  @*/
void different_bit_62(unsigned long long a, unsigned long long b)
{
  (void)a; (void)b;
}

/*@ requires a < 9223372036854775808;
  @ requires b == a + 9223372036854775808;
  @ assigns \nothing;
  @ ensures invalid_bit_63: a == b;
  @*/
void different_bit_63(unsigned long long a, unsigned long long b)
{
  (void)a; (void)b;
}
