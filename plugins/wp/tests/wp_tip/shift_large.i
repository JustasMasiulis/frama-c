/* run.config
   OPT:
*/

/* run.config_qualif
   OPT: -wp-prover qed,alt-ergo -wp-auto wp:bitshift -wp-timeout 3
*/

/* The invalid_* postconditions must remain unproved. Counts around the
   OCaml integer boundary must still denote mathematical powers of two. */

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 30) == value * 1073741824;
  @ ensures invalid_left: (value << 30) == value * 1073741823;
  @ ensures right: ((value + 1073741824) >> 30) ==
  @   (value + 1073741824) / 1073741824;
  @ ensures invalid_right: ((value + 1073741824) >> 30) == 0;
  @*/
void shift_30(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 31) == value * 2147483648;
  @ ensures invalid_left: (value << 31) == value * 2147483647;
  @ ensures right: ((value + 2147483648) >> 31) ==
  @   (value + 2147483648) / 2147483648;
  @ ensures invalid_right: ((value + 2147483648) >> 31) == 0;
  @*/
void shift_31(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 32) == value * 4294967296;
  @ ensures invalid_left: (value << 32) == value * 4294967295;
  @ ensures right: ((value + 4294967296) >> 32) ==
  @   (value + 4294967296) / 4294967296;
  @ ensures invalid_right: ((value + 4294967296) >> 32) == 0;
  @*/
void shift_32(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 61) == value * 2305843009213693952;
  @ ensures invalid_left: (value << 61) == value * 2305843009213693951;
  @ ensures right: ((value + 2305843009213693952) >> 61) ==
  @   (value + 2305843009213693952) / 2305843009213693952;
  @ ensures invalid_right: ((value + 2305843009213693952) >> 61) == 0;
  @*/
void shift_61(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 62) == value * 4611686018427387904;
  @ ensures invalid_left: (value << 62) == value * -4611686018427387904;
  @ ensures right: ((value + 4611686018427387904) >> 62) ==
  @   (value + 4611686018427387904) / 4611686018427387904;
  @ ensures invalid_right: ((value + 4611686018427387904) >> 62) == 0;
  @*/
void shift_62(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 63) == value * 9223372036854775808;
  @ ensures invalid_left: (value << 63) == value * 0;
  @ ensures right: ((value + 9223372036854775808) >> 63) ==
  @   (value + 9223372036854775808) / 9223372036854775808;
  @ ensures invalid_right: ((value + 9223372036854775808) >> 63) == 0;
  @*/
void shift_63(unsigned long long value)
{
  (void)value;
}

/*@ requires value > 0;
  @ assigns \nothing;
  @ ensures left: (value << 64) == value * 18446744073709551616;
  @ ensures invalid_left: (value << 64) == value * 1;
  @ ensures right: ((value + 18446744073709551616) >> 64) ==
  @   (value + 18446744073709551616) / 18446744073709551616;
  @ ensures invalid_right: ((value + 18446744073709551616) >> 64) == 0;
  @*/
void shift_64(unsigned long long value)
{
  (void)value;
}
