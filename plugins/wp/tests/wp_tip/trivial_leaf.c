/* run.config
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-prop extent,extent_invalid
*/

/* run.config_qualif
   OPT: -wp-prover tip -wp-script dry -wp-no-split -wp-rte -rte-initialized @all -warn-unsigned-overflow -warn-unsigned-downcast -wp-prop extent,extent_invalid
*/

/* A compound assignment changes the integer heap map but preserves the view.
   Three equality rewrites close extent with a trivial leaf; the matching false
   extent must stay unproved after the same rewrites. */

#include <stdint.h>

struct shape {
  uint32_t buckets;
  uint32_t elements;
  uint32_t stride;
};

struct item {
  uint64_t timestamp;
  uint64_t value;
  uint32_t source;
  uint32_t ordinal;
};

/*@
  \wp::strategy leaf_solver: \prover("qed");
  \wp::strategy leaf_buckets:
    \tactic("Wp.TacRewrite.Left",
      \when(after[shiftfield_F1_shape_buckets(view)] ==
        before[shiftfield_F1_shape_buckets(view)]),
      \children(leaf_solver)), leaf_solver;
  \wp::strategy leaf_elements:
    \tactic("Wp.TacRewrite.Left",
      \when(after[shiftfield_F1_shape_elements(view)] ==
        before[shiftfield_F1_shape_elements(view)]),
      \children(leaf_buckets)), leaf_buckets;
  \wp::strategy leaf_rewrite:
    \tactic("Wp.TacRewrite.Left",
      \when(after[shiftfield_F1_shape_stride(view)] ==
        before[shiftfield_F1_shape_stride(view)]),
      \children(leaf_elements)), leaf_elements;
  \wp::proof leaf_rewrite: extent, extent_invalid;
*/

/*@
  requires \valid_read(view) && \initialized(view);
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \separated(view, destination, source);
  requires 1 <= view->buckets <= 64 && 1 <= view->elements <= 64 && view->stride <= 64;
  assigns *destination;
  ensures \initialized(destination);
*/
void cep_toolchain_tactic_extent(struct shape* view, struct item* destination,
    const struct item* source) {
  (void)view;
  /*@ ghost uint32_t count = view->buckets * view->elements; */
  /*@ ghost uint32_t capture = count * view->stride; */
  *destination = *source;
  /*@ assert fields:
    view->buckets == \at(view->buckets, Pre) &&
    view->elements == \at(view->elements, Pre) &&
    view->stride == \at(view->stride, Pre); */
  /*@ assert extent: capture == view->buckets * view->elements * view->stride; */
}


/*@
  requires \valid_read(view) && \initialized(view);
  requires \valid(destination) && \valid_read(source) && \initialized(source);
  requires \separated(view, destination, source);
  requires 1 <= view->buckets <= 64 && 1 <= view->elements <= 64 && view->stride <= 64;
  assigns *destination;
  ensures \initialized(destination);
*/
void cep_toolchain_tactic_extent_wrong(struct shape* view, struct item* destination,
    const struct item* source) {
  (void)view;
  /*@ ghost uint32_t count = view->buckets * view->elements; */
  /*@ ghost uint32_t capture = count * view->stride; */
  *destination = *source;
  /*@ assert fields:
    view->buckets == \at(view->buckets, Pre) &&
    view->elements == \at(view->elements, Pre) &&
    view->stride == \at(view->stride, Pre); */
  /*@ assert extent_invalid: capture != view->buckets * view->elements * view->stride; */
}
