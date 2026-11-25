/* run.config
   PLUGIN: @PTEST_PLUGIN@ eva,inout,scope
   OPT: -machdep gcc_x86_64 -rte -no-warn-invalid-pointer -rte-initialized=@all -then -eva -eva-msg-key=-initial-state,-final-states,-summary -then -print
*/

/* At each return of a structure with no union and no array of unknown length
   (recursing through fields and array elements), -rte-initialized checks
   each scalar or non-empty array field, but not the padding: Eva validates
   the returns of fully written padded structures. Elements of arrays whose
   elements contain padding are checked one by one. A returned global
   variable, a union and a structure containing a union or an array of
   unknown length are not checked. */

struct effect { unsigned long long marking; unsigned char completion; };
struct table { struct effect rows[2]; unsigned short items[3]; };
struct flags { unsigned ready : 1; unsigned count : 7; };
struct empty_tail { int size; int none[0]; };
struct flexible { int size; int data[]; };
union word { unsigned long long value; unsigned char bytes[8]; };
struct optional {
  union { unsigned char empty; unsigned long long value; } storage;
  unsigned char engaged;
};

struct effect current;

struct effect make(unsigned long long m) {
  struct effect e;
  e.marking = m;
  e.completion = 1;
  return e;
}

struct table make_table(void) {
  struct table t;
  t.rows[0].marking = 1;
  t.rows[0].completion = 0;
  t.rows[1].marking = 2;
  t.rows[1].completion = 1;
  t.items[0] = 1;
  t.items[1] = 2;
  t.items[2] = 3;
  return t;
}

/* Invalid: completion is left uninitialized. */
struct effect partial(unsigned long long m) {
  struct effect e;
  e.marking = m;
  return e;
}

struct flags make_flags(void) {
  struct flags f;
  f.ready = 1;
  f.count = 2;
  return f;
}

struct empty_tail make_empty_tail(void) {
  struct empty_tail s;
  s.size = 0;
  return s;
}

struct flexible make_flexible(void) {
  struct flexible s;
  s.size = 0;
  return s;
}

struct effect get_current(void) {
  return current;
}

union word make_word(unsigned long long v) {
  union word w;
  w.value = v;
  return w;
}

struct optional make_optional(unsigned long long v) {
  struct optional o;
  o.storage.value = v;
  o.engaged = 1;
  return o;
}

int main(void) {
  struct effect e = make(5);
  struct table t = make_table();
  struct flags f = make_flags();
  struct empty_tail s = make_empty_tail();
  struct flexible x = make_flexible();
  struct effect g = get_current();
  union word w = make_word(7);
  struct optional o = make_optional(9);
  struct effect p = partial(3);
  return (int)p.marking;
}
