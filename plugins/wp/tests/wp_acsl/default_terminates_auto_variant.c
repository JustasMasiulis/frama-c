/* run.config
   OPT: -machdep x86_64 -warn-unsigned-overflow -generated-spec-custom=terminates:skip -wp -wp-rte -wp-default-terminates -wp-auto-variants -wp-prover qed -wp-fct count_up,drain_bits,halve_up,chunk_down,two_pointer,explicit_retry
   OPT: -machdep x86_64 -warn-unsigned-overflow -generated-spec-custom=terminates:skip -wp -wp-default-terminates -wp-auto-variants -wp-prover qed -wp-fct bad_infinite,bad_ext_call,bad_rec
*/
/* run.config_qualif
   OPT: -machdep x86_64 -warn-unsigned-overflow -generated-spec-custom=terminates:skip -wp -wp-rte -wp-default-terminates -wp-auto-variants -wp-prover qed,cvc5,z3 -wp-timeout 3 -wp-fct count_up,drain_bits,halve_up,chunk_down,two_pointer,explicit_retry
   OPT: -machdep x86_64 -warn-unsigned-overflow -generated-spec-custom=terminates:skip -wp -wp-default-terminates -wp-auto-variants -wp-prover qed,cvc5,z3 -wp-timeout 2 -wp-fct bad_infinite,bad_ext_call,bad_rec
*/

#include <stdint.h>

void count_up(uint32_t count) {
  uint32_t s = 0U;
  /*@ loop invariant 0 <= i <= count;
      loop assigns i, s; */
  for (uint32_t i = 0U; i < count; ++i) {
    s = i;
  }
}

void drain_bits(uint64_t pending) {
  /*@ loop assigns pending; */
  while (pending != 0ULL) {
    pending &= pending - 1ULL;
  }
}

void halve_up(uint32_t hole) {
  /*@ loop assigns hole; */
  while (hole != 0U) {
    hole = (hole - 1U) / 2U;
  }
}

void chunk_down(uint32_t rem) {
  /*@ loop assigns rem; */
  while (rem > 80U) {
    rem -= 80U;
  }
}

void two_pointer(uint32_t na, uint32_t nb) {
  uint32_t a = 0U;
  uint32_t b = 0U;
  /*@ loop invariant 0 <= a <= na && 0 <= b <= nb;
      loop assigns a, b; */
  while (a < na || b < nb) {
    if (a < na) ++a;
    else ++b;
  }
}

/*@ terminates \false; assigns \nothing; */
void explicit_retry(void) {
  /*@ loop assigns \nothing; */
  for (;;) {}
}

// Negative controls: all three must remain unproved.
void bad_infinite(uint32_t x) {
  /*@ loop assigns x; */
  while (x < 10U) {}
}

/*@ assigns \nothing; */
void external_callback(void);

void bad_ext_call(void) {
  external_callback();
}

void bad_rec(uint32_t n) {
  if (n > 0U) bad_rec(n - 1U);
}
