/* run.config
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast
   OPT: -wp-rte -wp-model Typed+nocast
*/

/* run.config_qualif
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast -wp-prover qed,alt-ergo -wp-timeout 3
   OPT: -wp-rte -wp-model Typed+nocast -wp-prover qed,alt-ergo -wp-timeout 3
*/

// Callers assume every field of a returned structure initialized, unless the
// structure contains a union or an array of unknown length (recursing through
// fields and array elements): such results are not assumed initialized at
// all. With -rte-initialized, each return of an assumed structure checks each
// of its scalar or array fields, but not its padding, except the return of a
// global variable, considered initialized.
// Without -rte-initialized (second configuration), no return is checked: the
// caller assumption is unchecked, and the partial functions are proved.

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

// Proved from the caller assumption: the obligation is partial's return.
/*@ assigns \nothing; */
unsigned char use_partial(unsigned long m) {
  struct effect e = partial(m);
  return e.completion;
}

struct inner { unsigned char tag; unsigned long value; };
struct nested { struct inner head; unsigned short items[3]; };

/*@ assigns \nothing; */
struct nested nested_full(void) {
  struct nested n;
  n.head.tag = 1;
  n.head.value = 2;
  n.items[0] = 3;
  n.items[1] = 4;
  n.items[2] = 5;
  return n;
}

// Not provable: n.head.value is left uninitialized.
/*@ assigns \nothing; */
struct nested nested_partial_struct(void) {
  struct nested n;
  n.head.tag = 1;
  n.items[0] = 3;
  n.items[1] = 4;
  n.items[2] = 5;
  return n;
}

// Not provable: n.items[2] is left uninitialized.
/*@ assigns \nothing; */
struct nested nested_partial_array(void) {
  struct nested n;
  n.head.tag = 1;
  n.head.value = 2;
  n.items[0] = 3;
  n.items[1] = 4;
  return n;
}

// Elements with padding are checked field by field.
struct table { struct effect rows[2]; };

/*@ assigns \nothing; */
struct table table_full(void) {
  struct table t;
  t.rows[0].marking = 1;
  t.rows[0].completion = 0;
  t.rows[1].marking = 2;
  t.rows[1].completion = 1;
  return t;
}

// Not provable: t.rows[1].completion is left uninitialized.
/*@ assigns \nothing; */
struct table table_partial(void) {
  struct table t;
  t.rows[0].marking = 1;
  t.rows[0].completion = 0;
  t.rows[1].marking = 2;
  return t;
}

struct flags { unsigned ready : 1; unsigned count : 7; };

// Not provable: f.count is left uninitialized.
/*@ assigns \nothing; */
struct flags flags_partial(void) {
  struct flags f;
  f.ready = 1;
  return f;
}

// Proved from the caller assumption: the obligation is flags_partial's return.
/*@ assigns \nothing; */
unsigned use_flags(void) {
  struct flags f = flags_partial();
  return f.count;
}

/*@ requires \valid_read(p) && \initialized(p);
    assigns \nothing; */
struct effect copy_initialized(const struct effect *p) {
  return *p;
}

// Not provable: *p may be partially initialized.
/*@ requires \valid_read(p);
    assigns \nothing; */
struct effect copy_unknown(const struct effect *p) {
  return *p;
}

/*@ requires \initialized(&e);
    assigns \nothing; */
struct effect identity_initialized(struct effect e) {
  return e;
}

// Not provable: a structure formal is not assumed initialized.
/*@ assigns \nothing; */
struct effect identity_unknown(struct effect e) {
  return e;
}

struct effect current;

// No return check: a global variable is considered initialized.
/*@ assigns \nothing; */
struct effect get_current(void) {
  return current;
}

union word { unsigned long value; unsigned char bytes[8]; };

// No return check: a union result is not assumed initialized.
/*@ assigns \nothing; */
union word make_word(unsigned long v) {
  union word w;
  w.value = v;
  return w;
}

// Not provable: no initialization of a union result is assumed.
/*@ assigns \nothing; */
unsigned long use_word(unsigned long v) {
  union word w = make_word(v);
  return w.value;
}

struct optional {
  union { unsigned char empty; unsigned long value; } storage;
  unsigned char engaged;
};

// No return check: the result contains a union.
/*@ assigns \nothing; */
struct optional make_optional(unsigned long v) {
  struct optional o;
  o.storage.value = v;
  o.engaged = 1;
  return o;
}

// Not provable: no initialization of a result containing a union is assumed.
/*@ assigns \nothing; */
unsigned char use_optional(unsigned long v) {
  struct optional o = make_optional(v);
  return o.engaged;
}
