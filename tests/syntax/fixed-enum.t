A fixed-base tag is complete before its enumerators are seen. A nested tag
must not change an outer tag of the same name. Keep these widths when the
printed C is parsed again, even with the full attribute printer enabled.

  $ cat > tags.i <<'EOF'
  > enum Tag : unsigned short;
  > enum Tag : unsigned short { Outer = sizeof(enum Tag) };
  > enum Byte : unsigned char {};
  > enum Signed : signed char { Minus = -1 };
  > enum Tag global_tag;
  > enum Byte bytes[3];
  > enum Signed signed_tag;
  > int local(void) {
  >   enum Tag : unsigned char { Inner = sizeof(enum Tag) };
  >   _Static_assert(sizeof(enum Tag) == 1 && Inner == 1, "inner width");
  >   return Inner;
  > }
  > _Static_assert(Outer == 2 && Minus == -1, "enumerator values");
  > EOF
  $ frama-c -no-autoload-plugins -machdep msvc_x86_64 -quiet -kernel-msg-key printer:attrs -print -ocode printed.i tags.i
  $ cat >> printed.i <<'EOF'
  > _Static_assert(sizeof(global_tag) == 2 && Outer == 2, "outer width");
  > _Static_assert(sizeof(bytes) == 3, "empty byte enum");
  > _Static_assert((enum Signed)-1 < 0 && Minus == -1, "signed representation");
  > EOF
  $ frama-c -no-autoload-plugins -machdep msvc_x86_64 -check -quiet printed.i

Reject an implicit enumerator that would wrap, and a redeclaration that would
change the representation of live objects.

  $ echo 'enum E : unsigned char { Last = 255, Next };' > overflow.i
  $ frama-c -no-autoload-plugins -quiet overflow.i > log 2>&1
  [1]
  $ grep -q 'Enumerator Next does not fit its underlying type' log
  $ echo 'enum E : unsigned char; enum E : unsigned short;' > conflict.i
  $ frama-c -no-autoload-plugins -quiet conflict.i > log 2>&1
  [1]
  $ grep -q 'Conflicting underlying types for enum E' log
