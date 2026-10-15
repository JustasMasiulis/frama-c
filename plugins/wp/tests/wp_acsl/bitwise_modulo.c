/* run.config
   OPT: -wp-prover qed -machdep x86_64 -wp-model Typed+nocast -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-smoke-tests
*/

/* run.config_qualif
   OPT: -wp-prover qed -machdep x86_64 -wp-model Typed+nocast -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-smoke-tests
*/

#include <stdint.h>

/*@ requires value >= 0;
    terminates \true; exits \false; assigns \nothing;
    ensures bit: (value & 1) == value % 2;
    ensures low: (value & 7) == value % 8;
    ensures byte: value % 256 == (value & 255); */
void mask_mod_nonnegative(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures bit: ((value & 1) == value % 2) <==> (value >= 0 || value % 2 == 0);
    ensures low: ((value & 7) == value % 8) <==> (value >= 0 || value % 8 == 0);
    ensures byte: (value % 256 == (value & 255)) <==> (value >= 0 || value % 256 == 0);
    ensures full: ((value & (((integer)1 << 64) - 1)) == value % ((integer)1 << 64)) <==>
      (value >= 0 || value % ((integer)1 << 64) == 0); */
void mask_mod_signed(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures bit: (value & 1) == value % 2;
    ensures low: value % 8 == (value & 7);
    ensures byte: (value & 255) == value % 256;
    ensures full: (value & (((integer)1 << 64) - 1)) == value % ((integer)1 << 64); */
void mask_mod_unsigned(uint64_t value) {}

/*@ requires value < 0 && value % 8 == 0;
    terminates \true; exits \false; assigns \nothing;
    ensures divisible: (value & 7) == value % 8; */
void mask_mod_negative_multiple(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures nested: ((left & right & 7) == (left & right) % 8) <==>
      ((left & right) >= 0 || (left & right) % 8 == 0); */
void mask_mod_nested(int64_t left, int64_t right) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_signed: (value & 1) == value % 2; */
void mask_mod_wrong_signed(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_mask: (value & 3) == value % 8; */
void mask_mod_wrong_mask(uint64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_operand: (left & 7) == right % 8; */
void mask_mod_wrong_operand(uint64_t left, uint64_t right) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_extra_operand: (left & right & 7) == left % 8; */
void mask_mod_wrong_extra_operand(uint64_t left, uint64_t right) {}

/*@ requires value < 0;
    terminates \true; exits \false; assigns \nothing;
    ensures invalid_negative: (value & 7) == value % 8; */
void mask_mod_wrong_negative(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_characterization: ((value & 7) == value % 8) <==> value >= 0; */
void mask_mod_wrong_characterization(int64_t value) {}

/*@ terminates \true; exits \false; assigns \nothing;
    ensures invalid_zero_mask: ((value & 0) == value % 1) <==> value >= 0; */
void mask_mod_wrong_zero_mask(int64_t value) {}
