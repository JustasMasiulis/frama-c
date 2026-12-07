/* run.config
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed -wp-fct range_preserve,struct_preserve,struct_array_preserve
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed -wp-prop=@invariant -wp-fct loop_preserve
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed -wp-fct bad_partial_range,bad_uninit_overwrite,bad_struct_uninit
*/
/* run.config_qualif
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed -wp-fct range_preserve,struct_preserve,struct_array_preserve
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed,z3 -wp-timeout 3 -wp-fct loop_preserve
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed,cvc5,z3 -wp-timeout 2 -wp-fct bad_partial_range,bad_uninit_overwrite,bad_struct_uninit
*/

struct S { int x; int y; };

/*@ requires n >= 1;
    requires \valid(arr + (0 .. n-1));
    requires \valid(b) && \valid(c);
    requires \initialized(arr + (0 .. n-1));
    assigns *b, *c, arr[0];
    ensures \initialized(arr + (0 .. n-1));
*/
void range_preserve(int *arr, int n, int *b, int *c) {
  *b = 1;
  *c = 2;
  arr[0] = 3;
}

/*@ requires n >= 1;
    requires \valid(arr + (0 .. n-1));
    requires \valid(b);
    requires \initialized(arr + (0 .. n-1));
    assigns *b, arr[0 .. n-1];
    ensures \initialized(arr + (0 .. n-1));
*/
void loop_preserve(int *arr, int n, int *b) {
  /*@ loop invariant 0 <= i <= n;
      loop invariant \initialized(arr + (0 .. n-1));
      loop assigns i, *b, arr[0 .. n-1];
      loop variant n - i;
  */
  for (int i = 0; i < n; i++) {
    *b = i;
    arr[i] = i + 1;
  }
}

/*@ requires \valid(s) && \valid(b) && \valid(c);
    requires \initialized(s);
    assigns *b, *c;
    ensures \initialized(s);
*/
void struct_preserve(struct S *s, int *b, int *c) {
  *b = 7;
  *c = 8;
}

/*@ requires n >= 1;
    requires \valid(ss + (0 .. n-1)) && \valid(b);
    requires \initialized(ss + (0 .. n-1));
    assigns *b;
    ensures \initialized(ss + (0 .. n-1));
*/
void struct_array_preserve(struct S *ss, int n, int *b) {
  *b = 9;
}

// Negative 1: partial range [0..n-2] must not prove [0..n-1].
/*@ requires n >= 2;
    requires \valid(arr + (0 .. n-1)) && \valid(b);
    requires \initialized(arr + (0 .. n-2));
    assigns *b;
    ensures \initialized(arr + (0 .. n-1));
*/
void bad_partial_range(int *arr, int n, int *b) {
  *b = 1;
}

// Negative 2: uninitialized write may overwrite an array element.
/*@ requires n >= 1;
    requires \valid(arr + (0 .. n-1)) && \valid(b);
    requires \initialized(arr + (0 .. n-1));
    assigns *b;
    ensures \initialized(arr + (0 .. n-1));
*/
void bad_uninit_overwrite(int *arr, int n, int *b) {
  int uninit;
  *b = uninit;
}

// Negative 3: uninitialized write may overwrite a struct field.
/*@ requires \valid(s) && \valid(b);
    requires \initialized(s);
    assigns *b;
    ensures \initialized(s);
*/
void bad_struct_uninit(struct S *s, int *b) {
  int uninit;
  *b = uninit;
}
