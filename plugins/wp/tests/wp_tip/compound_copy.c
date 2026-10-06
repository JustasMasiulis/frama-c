/* run.config
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-rte -rte-initialized @all -wp-prop copy_frame,copy_frame_invalid
*/

/* run.config_qualif
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-rte -rte-initialized @all -wp-prop copy_frame,copy_frame_invalid
*/

/* Ordinary compound copies use different destination and source addresses.
   Havoc must preserve a separated cell and rebase copied cells to the source.
   The matching false frame must stay unproved under the same tactic. */

struct copy_record {
  unsigned first;
  unsigned middle;
  unsigned last;
};

/*@
  \wp::strategy copy_solver: \prover("qed");
  \wp::strategy copy_havoc:
    \tactic("Wp.havoc", \ingoal(memcpy((..))[position]),
      \children(copy_solver)), copy_solver;
  \wp::proof copy_havoc: copy_frame, copy_frame_invalid;
*/

/*@
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \valid_read(survivor) && \initialized(survivor);
  requires \separated(survivor, destination);
  assigns *destination;
  ensures copied_first: destination->first == \old(source->first);
  ensures copied_middle: destination->middle == \old(source->middle);
  ensures copied_last: destination->last == \old(source->last);
  ensures \initialized(destination);
  ensures copy_frame: *survivor == \old(*survivor);
*/
void compound_copy(struct copy_record* destination,
                   const struct copy_record* source, const unsigned* survivor) {
  (void)survivor;
  *destination = *source;
}

/*@
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \valid_read(survivor) && \initialized(survivor);
  requires \separated(survivor, destination);
  assigns *destination;
  ensures copy_frame_invalid: *survivor != \old(*survivor);
*/
void compound_copy_invalid_frame(struct copy_record* destination,
                                 const struct copy_record* source,
                                 const unsigned* survivor) {
  (void)survivor;
  *destination = *source;
}

/* The same function permits an exact self-copy and a source/survivor alias. */
/*@
  requires \valid(record) && \initialized(record);
  requires \valid_read(survivor) && \initialized(survivor);
  requires \separated(survivor, record);
  assigns *record;
  ensures record->first == \old(record->first);
  ensures record->middle == \old(record->middle);
  ensures record->last == \old(record->last);
*/
void compound_copy_self(struct copy_record* record, const unsigned* survivor) {
  compound_copy(record, record, survivor);
}

/*@
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \separated(destination, &source->last);
  assigns *destination;
  ensures destination->first == \old(source->first);
  ensures destination->middle == \old(source->middle);
  ensures destination->last == \old(source->last);
*/
void compound_copy_source_alias(struct copy_record* destination,
                               const struct copy_record* source) {
  compound_copy(destination, source, &source->last);
}

/* Copying a partially initialized record must not initialize its missing field. */
/*@
  requires \valid(destination) && \valid_read(source);
  requires \initialized(&source->first);
  requires !\initialized(&source->middle);
  requires \separated(destination, source);
  assigns *destination;
  ensures copied_partial: \initialized(&destination->first);
  ensures copied_missing_invalid: \initialized(&destination->middle);
*/
void compound_copy_partial(struct copy_record* destination,
                          const struct copy_record* source) {
  *destination = *source;
}
