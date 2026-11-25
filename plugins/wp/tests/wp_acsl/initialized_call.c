/* run.config
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast
*/

/* run.config_qualif
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast -wp-prover qed,alt-ergo -wp-timeout 3
*/

#include <stdbool.h>

/*@ assigns \nothing; ensures \result == 4; */
int plain(void) { return 4; }

/*@ assigns \result \from \nothing; ensures \result == 4; */
int with_result(void) { return 4; }

/*@ assigns \nothing; ensures \result; */
bool flag(void) { return true; }

/*@ assigns \nothing; ensures \result == p; */
int *pointer(int *p) { return p; }

/*@ assigns \nothing; ensures \result == 1.0; */
double floating(void) { return 1.0; }

/*@ assigns \nothing; ensures \result == 8; */
int use_plain(void)
{
  const int a = plain();
  int b = 0;
  b = with_result();
  return a + b;
}

/*@ assigns \nothing; ensures \result; */
bool use_flag(void)
{
  const bool value = flag();
  return value;
}

/*@ assigns \nothing; ensures \result == p; */
int *use_pointer(int *p)
{
  int *value = pointer(p);
  return value;
}

/*@ assigns \nothing; ensures \result == 1.0; */
double use_floating(void)
{
  const double value = floating();
  return value;
}

/*@ assigns \nothing; */
void discard(void)
{
  plain();
  flag();
  pointer(0);
  floating();
}

struct pair { int first; int second; };

/* Not provable: value.second is left uninitialized at the return. This RTE
   initialization assertion is the obligation that a structure result is
   fully initialized. */
/*@ assigns \nothing; ensures \result.first == 4; */
struct pair partial(void)
{
  struct pair value;
  value.first = 4;
  return value;
}

/* Callers assume every field of a structure result initialized: proved here,
   and checked by partial's return assertion. */
/*@ assigns \nothing; */
void use_partial(void)
{
  struct pair value = partial();
  //@ check assumed_initialized: \initialized(&value.second);
}

/* Initializing the destination must preserve other initialization states. */
/*@ requires \valid(destination);
  @ assigns *destination;
  @ ensures \initialized(destination);
  @*/
void store_result(int *destination)
{
  int untouched;
  *destination = plain();
  //@ check invalid_untouched: \initialized(&untouched);
}
