/* run.config
   OPT: -machdep x86_64
   OPT: -machdep msvc_x86_64
*/

/* run.config_qualif
   OPT: -machdep x86_64 -wp-prover cvc5,alt-ergo -wp-timeout 15
   OPT: -machdep msvc_x86_64 -wp-prover cvc5,alt-ergo -wp-timeout 15
*/

#include "__fc_gcc_builtins.h"
#include <limits.h>

/* Check exact bit positions and counts for each argument width. The explicit
   include also makes the GCC declarations available on the MSVC machdep. */

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected: (x & (1 << \result)) != 0;
  @ ensures lower: \forall integer k; 0 <= k < \result ==>
  @   (x & (1 << k)) == 0;
  @*/
int trailing_int(unsigned int x) { return __builtin_ctz(x); }

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected:
  @   (x & (1 << (CHAR_BIT * sizeof(x) - 1 - \result))) != 0;
  @ ensures higher: \forall integer k;
  @   CHAR_BIT * sizeof(x) - \result <= k < CHAR_BIT * sizeof(x) ==>
  @   (x & (1 << k)) == 0;
  @*/
int leading_int(unsigned int x) { return __builtin_clz(x); }

/*@ assigns \nothing; ensures \result == 0; */
int zero_int(void) { return __builtin_popcount(0); }

/*@ assigns \nothing; ensures \result == 1; */
int one_int(void) { return __builtin_popcount(1); }

/*@ assigns \nothing; ensures \result == 2; */
int two_int(void) { return __builtin_popcount(3); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned int); */
int full_int(void) { return __builtin_popcount((unsigned int)-1); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned int) - 1; */
int top_int(void)
{
  return __builtin_ctz((unsigned int)1 << (CHAR_BIT * sizeof(unsigned int) - 1));
}

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned int) - 1; */
int bottom_int(void) { return __builtin_clz(1); }

/*@ assigns \nothing; ensures invalid_count: \result == 0; */
int wrong_int(void) { return __builtin_popcount(1); }

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected: (x & (1 << \result)) != 0;
  @ ensures lower: \forall integer k; 0 <= k < \result ==>
  @   (x & (1 << k)) == 0;
  @*/
int trailing_l(unsigned long x) { return __builtin_ctzl(x); }

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected:
  @   (x & (1 << (CHAR_BIT * sizeof(x) - 1 - \result))) != 0;
  @ ensures higher: \forall integer k;
  @   CHAR_BIT * sizeof(x) - \result <= k < CHAR_BIT * sizeof(x) ==>
  @   (x & (1 << k)) == 0;
  @*/
int leading_l(unsigned long x) { return __builtin_clzl(x); }

/*@ assigns \nothing; ensures \result == 0; */
int zero_l(void) { return __builtin_popcountl(0); }

/*@ assigns \nothing; ensures \result == 1; */
int one_l(void) { return __builtin_popcountl(1); }

/*@ assigns \nothing; ensures \result == 2; */
int two_l(void) { return __builtin_popcountl(3); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long); */
int full_l(void) { return __builtin_popcountl((unsigned long)-1); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long) - 1; */
int top_l(void)
{
  return __builtin_ctzl((unsigned long)1 << (CHAR_BIT * sizeof(unsigned long) - 1));
}

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long) - 1; */
int bottom_l(void) { return __builtin_clzl(1); }

/*@ assigns \nothing; ensures invalid_count: \result == 0; */
int wrong_l(void) { return __builtin_popcountl(1); }

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected: (x & (1 << \result)) != 0;
  @ ensures lower: \forall integer k; 0 <= k < \result ==>
  @   (x & (1 << k)) == 0;
  @*/
int trailing_ll(unsigned long long x) { return __builtin_ctzll(x); }

/*@ requires x != 0;
  @ assigns \nothing;
  @ ensures selected:
  @   (x & (1 << (CHAR_BIT * sizeof(x) - 1 - \result))) != 0;
  @ ensures higher: \forall integer k;
  @   CHAR_BIT * sizeof(x) - \result <= k < CHAR_BIT * sizeof(x) ==>
  @   (x & (1 << k)) == 0;
  @*/
int leading_ll(unsigned long long x) { return __builtin_clzll(x); }

/*@ assigns \nothing; ensures \result == 0; */
int zero_ll(void) { return __builtin_popcountll(0); }

/*@ assigns \nothing; ensures \result == 1; */
int one_ll(void) { return __builtin_popcountll(1); }

/*@ assigns \nothing; ensures \result == 2; */
int two_ll(void) { return __builtin_popcountll(3); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long long); */
int full_ll(void) { return __builtin_popcountll((unsigned long long)-1); }

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long long) - 1; */
int top_ll(void)
{
  return __builtin_ctzll((unsigned long long)1 << (CHAR_BIT * sizeof(unsigned long long) - 1));
}

/*@ assigns \nothing; ensures \result == CHAR_BIT * sizeof(unsigned long long) - 1; */
int bottom_ll(void) { return __builtin_clzll(1); }

/*@ assigns \nothing; ensures invalid_count: \result == 0; */
int wrong_ll(void) { return __builtin_popcountll(1); }
