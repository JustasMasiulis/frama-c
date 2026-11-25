/* run.config
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast
*/

/* run.config_qualif
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast -wp-prover qed,alt-ergo -wp-timeout 3
*/

// Callers assume every field of a returned structure initialized; with
// -rte-initialized each return of a structure must prove it.

struct effect { unsigned long marking; unsigned char completion; };

/*@ assigns \nothing; */
struct effect make(unsigned long m);

/*@ assigns \nothing; */
unsigned long use(unsigned long m) {
  struct effect e = make(m);
  //@ check returned: \initialized(&e);
  if (e.completion != 0U) return 0U;
  return e.marking;
}

/*@ assigns \nothing; */
struct effect full(unsigned long m) {
  struct effect e;
  e.marking = m;
  e.completion = 1;
  return e;
}

// Not provable: completion is left uninitialized at the return.
/*@ assigns \nothing; */
struct effect partial(unsigned long m) {
  struct effect e;
  e.marking = m;
  return e;
}
