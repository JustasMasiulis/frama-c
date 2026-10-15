/* run.config
   OPT: -wp-prover qed -machdep x86_64 -wp-model Typed+nocast -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-smoke-tests
*/

/* run.config_qualif
   OPT: -wp-prover qed -machdep x86_64 -wp-model Typed+nocast -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-smoke-tests
*/

// Symbolic AND bounds retain the sign split; least-bit removal needs
// a nonzero operand. False signed/n-ary/zero/strict variants stay open.

#include <stdint.h>

/*@ terminates \true; exits \false; assigns \nothing;
    ensures upper_left: (a & b) <= a;
    ensures upper_right: (a & b) <= b; */
void mask_unsigned(uint64_t a, uint64_t b) {}

/*@ requires a >= 0;
    terminates \true; exits \false; assigns \nothing;
    ensures upper_left: (a & b) <= a; */
void mask_nonnegative(int64_t a, int64_t b) {}

/*@ requires bits != 0;
    terminates \true; exits \false; assigns \nothing;
    ensures progress: (bits & (bits - 1)) < bits; */
void mask_progress(uint64_t bits) {}

/*@ requires bits != 0;
    terminates \true; exits \false; assigns \nothing;
    ensures progress: (bits & (bits - 1)) < bits;
    ensures commuted_progress: ((bits - 1) & bits) < bits; */
void mask_signed_progress(int64_t bits) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures clear_order: (bits <= (bits & (bits - 1))) <==> bits == 0;
    ensures clear_strict: ((bits & (bits - 1)) < bits) <==> bits != 0; */
void mask_clear_identity(int64_t bits) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures clear_integer: \forall integer x; ((x & (x - 1)) < x) <==> x != 0; */
void mask_integer_identity(void) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures sign_split: ((a & b & c) <= a) <==> (a >= 0 || (b < 0 && c < 0)); */
void mask_sign_split(int64_t a, int64_t b, int64_t c) {}

/*@ requires bits != 0;
    terminates \true; exits \false; assigns \nothing;
    ensures native_progress: \result < bits; */
uint64_t mask_native64(uint64_t bits) {
  return bits & (bits - 1U);
}

/*@ requires bits != 0;
    terminates \true; exits \false; assigns \nothing;
    ensures native_progress: \result < bits; */
uint32_t mask_native32(uint32_t bits) {
  return bits & (bits - 1U);
}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_signed: (a & b) <= a; */
void mask_signed_wrong(int64_t a, int64_t b) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_strict: (a & b) < a; */
void mask_strict_wrong(uint64_t a, uint64_t b) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_zero_progress: (bits & (bits - 1)) < bits; */
void mask_zero_wrong(uint64_t bits) {}

/*@ requires x < 0 && y >= 0;
    terminates \true; exits \false; assigns \nothing;
    ensures invalid_nary_progress: (x & (x - 1) & y) < x; */
void mask_nary_wrong(int64_t x, int64_t y) {}

/*@ requires bits != 0;
    terminates \true; exits \false; assigns \nothing;
    ensures invalid_clear_two: (bits & (bits - 2)) < bits; */
void mask_clear_two_wrong(uint64_t bits) {}
