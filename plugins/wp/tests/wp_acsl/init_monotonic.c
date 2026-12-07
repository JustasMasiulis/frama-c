/* run.config
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-rte -rte-initialized @all -wp-simplify-init-monotonic -wp-prover qed -wp-fct keep_init_unseparated
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed -wp-fct bad_uninit_overwrite,bad_not_init
*/
/* run.config_qualif
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-rte -rte-initialized @all -wp-simplify-init-monotonic -wp-prover qed -wp-fct keep_init_unseparated
   OPT: -machdep x86_64 -wp-model Typed+nocast -wp -wp-simplify-init-monotonic -wp-prover qed,cvc5,z3 -wp-timeout 2 -wp-fct bad_uninit_overwrite,bad_not_init
*/

// Positive: 5 unseparated stores of initialized values preserve \initialized(a) by Qed alone.
/*@ requires \valid(a) && \initialized(a);
    requires \valid(p1) && \valid(p2) && \valid(p3) && \valid(p4) && \valid(p5);
    assigns *p1, *p2, *p3, *p4, *p5;
    ensures \initialized(a); */
int keep_init_unseparated(int *a, int *p1, int *p2, int *p3, int *p4, int *p5) {
  *p1 = 1;
  *p2 = 2;
  *p3 = 3;
  *p4 = 4;
  *p5 = 5;
  return *a;
}

// Negative 1: copying potentially uninitialized *u to *p1 may overwrite *a.
/*@ requires \valid(a) && \initialized(a) && \valid(p1) && \valid_read(u);
    assigns *p1;
    ensures \initialized(a); */
void bad_uninit_overwrite(int *a, int *p1, const int *u) {
  *p1 = *u;
}

// Negative 2: *a is not initialized initially; writing *p1 does not initialize *a.
/*@ requires \valid(a) && \valid(p1);
    assigns *p1;
    ensures \initialized(a); */
void bad_not_init(int *a, int *p1) {
  *p1 = 1;
}
