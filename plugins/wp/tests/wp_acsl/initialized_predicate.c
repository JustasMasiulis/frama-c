/* run.config
   OPT: -wp-rte -warn-unsigned-overflow -rte-initialized @all
*/

/* run.config_qualif
   OPT: -wp-rte -warn-unsigned-overflow -rte-initialized @all -wp-prover alt-ergo -wp-timeout 3
*/

/*@ predicate bounded{L}(unsigned *p, integer n) =
  @   0 <= n <= 8 && \initialized(p);
  @ predicate nested{L}(unsigned *p, integer n) = bounded(p, n);
  @ predicate alternative{L}(unsigned *p, integer n) =
  @   (n == 0 && \initialized(p)) || (n == 8 && !\initialized(p));
  @ predicate negative{L}(unsigned *p, integer n) =
  @   !(n > 8 || !\initialized(p));
  @ predicate recursive{L}(unsigned *p, integer n) =
  @   n == 0 ? \initialized(p) : 0 < n <= 8 && recursive(p, n - 1);
  @*/

/*@ requires bounded(p, n); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned combined(unsigned *p, unsigned n) { return n + 1; }

/*@ requires n <= 8; requires \initialized(p); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned separate(unsigned *p, unsigned n) { return n + 1; }

/*@ requires nested(p, n); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned wrapped(unsigned *p, unsigned n) { return n + 1; }

/*@ requires alternative(p, n); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned disjunction(unsigned *p, unsigned n) { return n + 1; }

/*@ requires negative(p, n); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned negation(unsigned *p, unsigned n) { return n + 1; }

/*@ requires recursive(p, n); assigns \nothing;
  @ ensures \result == n + 1;
  @*/
unsigned recursion(unsigned *p, unsigned n) { return n + 1; }

/* Keeping a negative predicate must not turn it into a positive bound. */
/*@ requires !bounded(p, n); assigns \nothing;
  @ ensures invalid_bound: n <= 8;
  @*/
void unbounded(unsigned *p, unsigned n) { (void)p; (void)n; }
