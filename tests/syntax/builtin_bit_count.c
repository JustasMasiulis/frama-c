/* run.config
   OPT: -machdep gcc_x86_64 -no-print-libc -print -ocode ./ocode_@PTEST_NUMBER@_@PTEST_NAME@.c -then -ocode="" ./ocode_@PTEST_NUMBER@_@PTEST_NAME@.c -print
   OPT: -machdep msvc_x86_64 -no-print-libc -print -ocode ./ocode_@PTEST_NUMBER@_@PTEST_NAME@.c -then -ocode="" ./ocode_@PTEST_NUMBER@_@PTEST_NAME@.c -print
*/

/* Builtin logic must remain available after printing and reparsing under
   both machine descriptions, without a native dependency on Frama-C headers. */
#include "__fc_gcc_builtins.h"

/*@ assigns \nothing;
  @ ensures \result == __fc_bit_count(x, __CHAR_BIT * sizeof(x));
  @*/
int count(unsigned x)
{
  return __builtin_popcount(x);
}
