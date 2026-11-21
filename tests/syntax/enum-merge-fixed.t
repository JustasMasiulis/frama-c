Unrelated tags may have the same name and enumerators, but different sizes.
For a shared object, an opaque fixed-base declaration and its definition must
instead refer to the same enum, regardless of translation-unit order.

  $ cat > opaque.i <<'EOF'
  > enum Private { Value };
  > enum Private wide = Value;
  > enum Shared : unsigned char;
  > extern enum Shared x;
  > int read_x(void) { return x; }
  > EOF
  $ cat > definition.i <<'EOF'
  > enum __attribute__((packed)) Private { Value };
  > enum Private narrow = Value;
  > enum Shared : unsigned char;
  > extern enum Shared x;
  > enum Shared : unsigned char { Flag = 7 };
  > enum Shared x = Flag;
  > EOF
  $ fc() { frama-c -no-autoload-plugins -machdep gcc_x86_64 -std=c23 -quiet -check "$@"; }
  $ check_merge() {
  >   fc -print -ocode merged.i "$@" &&
  >   grep -Eq '^enum Shared x[ ;=]' merged.i &&
  >   printf '%s\n' '_Static_assert(sizeof(wide) == 4 && sizeof(narrow) == 1, "private types");' '_Static_assert(sizeof(x) == 1 && Flag == 7, "shared enum");' >> merged.i &&
  >   fc merged.i;
  > }
  $ check_merge opaque.i definition.i
  $ check_merge definition.i opaque.i

Unlike private tags, different representations on a used external object
are incompatible. An empty definition is not an opaque declaration either.

  $ cat > conflict.i <<'EOF'
  > enum Shared : unsigned short { Flag };
  > enum Shared x = Flag;
  > int conflict(void) { return x; }
  > EOF
  $ fc opaque.i conflict.i > log 2>&1
  [1]
  $ grep -q 'Incompatible declaration for x' log
  $ grep -q 'different enumeration representations' log
  $ cat > empty.i <<'EOF'
  > enum Shared : unsigned char {};
  > extern enum Shared x;
  > int empty(void) { return x; }
  > EOF
  $ fc empty.i definition.i > log 2>&1
  [1]
  $ grep -q 'different number of enumeration elements' log
