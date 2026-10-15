/* run.config
   OPT: -wp -wp-model Bytes -machdep x86_64 -wp-rte -rte-initialized @all -wp-prover z3,cvc5,alt-ergo -wp-timeout 2 -wp-par 1 -wp-smoke-tests -wp-check-memory-model
*/

/* run.config_qualif
   OPT: -wp -wp-model Bytes -machdep x86_64 -wp-rte -rte-initialized @all -wp-prover z3,cvc5,alt-ergo -wp-timeout 2 -wp-par 1 -wp-smoke-tests -wp-check-memory-model
*/

// Exercise byte storage and initialization, then reject false value and flag claims.

#include <stdbool.h>
#include <stdint.h>

/*@
  requires \valid_read(value) && \initialized(value);
  terminates \true;
  exits \false;
  assigns \nothing;
  ensures \result == *value;
*/
bool read_bool(const bool* value) {
  return *value;
}

/*@
  requires \valid(value);
  terminates \true;
  exits \false;
  assigns *value;
  ensures \initialized(value) && !*value;
  ensures \initialized((unsigned char*)value);
  ensures *(unsigned char*)value == 0;
*/
void initialize_bool(bool* value) {
  *value = false;
}

/*@
  requires \valid(value);
  terminates \true;
  exits \false;
  assigns *value;
  ensures \initialized(value);
  ensures *value == (input != 0);
  ensures *(unsigned char*)value == (input != 0);
*/
void convert_bool(bool* value, int32_t input) {
  *value = input;
}

/*@
  requires \valid(values + (0 .. 1)) && \initialized(values + (0 .. 1));
  terminates \true;
  exits \false;
  assigns values[0];
  ensures \initialized(values + (0 .. 1));
  ensures values[0] && values[1] == \old(values[1]);
*/
void neighboring_bool(bool* values) {
  values[0] = true;
}

/*@
  requires \valid(values + (0 .. 1));
  terminates \true;
  exits \false;
  assigns values[0];
  ensures \initialized(values);
  ensures !\initialized{Pre}(values + 1) ==> !\initialized(values + 1);
*/
void initialize_one_bool(bool* values) {
  values[0] = false;
}

/*@
  requires \valid(value);
  requires input <= 1;
  terminates \true;
  exits \false;
  assigns *value;
  ensures \initialized(value);
  ensures *value == input;
*/
void initialize_through_byte(bool* value, unsigned char input) {
  *(unsigned char*)value = input;
}

struct bool_pair {
  bool first;
  bool second;
};

/*@
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \separated(destination, source);
  terminates \true;
  exits \false;
  assigns *destination;
  ensures \initialized(destination);
  ensures destination->first == source->first && destination->second == source->second;
*/
void copy_bool_pair(struct bool_pair* destination, const struct bool_pair* source) {
  *destination = *source;
}

/*@
  requires \valid(destination) && \valid_read(source);
  requires \initialized(&source->first) && !\initialized(&source->second);
  requires \separated(destination, source);
  terminates \true;
  exits \false;
  assigns *destination;
  ensures \initialized(&destination->first) && !\initialized(&destination->second);
*/
void copy_partial_bool_pair(struct bool_pair* destination, const struct bool_pair* source) {
  *destination = *source;
}

// False controls must remain unproved.

/*@
  requires \valid_read(value);
  terminates \true;
  exits \false;
  assigns \nothing;
*/
bool uninitialized_bool(const bool* value) {
  return *value;
}

/*@
  requires \valid(value);
  terminates \true;
  exits \false;
  assigns *value;
  ensures !*value;
*/
void incorrect_bool_value(bool* value) {
  *value = true;
}

/*@
  requires \valid(values + (0 .. 1));
  terminates \true;
  exits \false;
  assigns values[1];
  ensures \initialized(values);
*/
void wrong_bool_destination(bool* values) {
  values[1] = false;
}

/*@
  requires \valid(values);
  terminates \true;
  exits \false;
  assigns values[0];
  ensures \initialized((unsigned char*)values + 1);
*/
void neighboring_byte_uninitialized(bool* values) {
  values[0] = false;
}
