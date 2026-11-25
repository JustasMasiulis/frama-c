/* run.config
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast
*/

/* run.config_qualif
   OPT: -wp-rte -rte-initialized @all -wp-model Typed+nocast -wp-prover qed,cvc5 -wp-timeout 3 -wp-cache rebuild
*/

struct pair { int first; int second; };
struct nested { struct pair pair; int units[2]; };
struct matrix { int cells[2][2]; };

/*@ requires \initialized(&value);
  @ assigns \nothing;
  @ ensures \result == value.second;
  @*/
int read_pair(struct pair value)
{
  return value.second;
}

/*@ requires \initialized(&value.second);
  @ assigns \nothing;
  @ ensures \result == value.second;
  @*/
int read_second(struct pair value)
{
  return value.second;
}

/*@ requires \initialized(&value);
  @ assigns \nothing;
  @ ensures \result == value.units[1];
  @*/
int read_nested(struct nested value)
{
  return value.units[1];
}

/*@ assigns \nothing; ensures \result == 4; */
int construct_pair(void)
{
  struct pair value = {1, 4};
  return read_pair(value);
}

/*@ requires \valid_read(source) && \initialized(source);
  @ assigns \nothing;
  @ ensures \result == source->second;
  @*/
int copy_pair(const struct pair *source)
{
  struct pair value = *source;
  return read_pair(value);
}

/* An initialized required field is sufficient even when another field is not. */
/*@ assigns \nothing; ensures \result == 4; */
int partial_second(void)
{
  struct pair value;
  value.second = 4;
  return read_second(value);
}

/* The whole-object precondition must reject an uninitialized second field. */
/*@ assigns \nothing; */
int partial_pair(void)
{
  struct pair value;
  value.first = 1;
  return read_pair(value);
}

/*@ assigns \nothing; */
int partial_copy(void)
{
  struct pair source;
  source.first = 1;
  struct pair value = source;
  return read_pair(value);
}

/*@ assigns \nothing; ensures \result == 4; */
int construct_nested(void)
{
  struct nested value = {{1, 2}, {3, 4}};
  return read_nested(value);
}

/*@ assigns \nothing; */
int partial_nested(void)
{
  struct nested value;
  value.pair.first = 1;
  value.pair.second = 2;
  value.units[0] = 3;
  return read_nested(value);
}

/*@ requires \initialized(&value.units[index]);
  @ assigns \nothing;
  @ ensures \result == 0;
  @*/
int initialized_index(struct nested value, int index)
{
  return 0;
}

/*@ assigns \nothing; ensures \result == 0; */
int first_index(void)
{
  struct nested value = {{1, 2}, {3, 4}};
  return initialized_index(value, 0);
}

/*@ assigns \nothing; ensures \result == 0; */
int last_index(void)
{
  struct nested value = {{1, 2}, {3, 4}};
  return initialized_index(value, 1);
}

/* Both out-of-range offsets must fail even for a fully initialized array. */
/*@ assigns \nothing; */
int after_index(void)
{
  struct nested value = {{1, 2}, {3, 4}};
  return initialized_index(value, 2);
}

/*@ assigns \nothing; */
int before_index(void)
{
  struct nested value = {{1, 2}, {3, 4}};
  return initialized_index(value, -1);
}

/* The individual initialized cell remains usable in a partial aggregate. */
/*@ assigns \nothing; ensures \result == 0; */
int partial_first_index(void)
{
  struct nested value;
  value.units[0] = 3;
  return initialized_index(value, 0);
}

/*@ assigns \nothing; */
int partial_last_index(void)
{
  struct nested value;
  value.units[0] = 3;
  return initialized_index(value, 1);
}

/* Body-side formal initialization has the same array domain as call transport.
   Copying a fully initialized aggregate cannot initialize nonexistent cells. */
/*@ assigns \nothing; */
void outside_formal_array(struct nested value)
{
  struct nested complete = {{1, 2}, {3, 4}};
  value = complete;
  //@ check invalid_after_formal: \initialized(&value.units[2]);
  //@ check invalid_before_formal: \initialized(&value.units[-1]);
}

/*@ requires \initialized(&value.second);
  @ assigns \nothing;
  @ ensures \old(\initialized(&value.second));
  @ ensures \at(\initialized(&value.second), Pre);
  @ ensures \initialized{Pre}(\at(&value.second, Pre));
  @ ensures \result == 0;
  @*/
int old_second(struct pair value)
{
  value.second = 0;
  return value.second;
}

/*@ assigns \nothing; ensures \result == 0; */
int use_old_second(void)
{
  struct pair value;
  value.second = 4;
  return old_second(value);
}

/* Initializing the callee's copy cannot change its pre-state snapshot. */
/*@ requires !\initialized(&value.first);
  @ requires \initialized(&value.second);
  @ assigns \nothing;
  @ ensures \old(\initialized(&value.second));
  @ ensures \result == 1;
  @*/
int mutate_first(struct pair value)
{
  value.first = 1;
  //@ check valid_new_first: \initialized(&value.first);
  //@ check invalid_old_first: \at(\initialized(&value.first), Pre);
  return value.first;
}

/*@ assigns \nothing; ensures \result == 1; */
int use_mutate_first(void)
{
  struct pair value;
  value.second = 4;
  return mutate_first(value);
}

/* The let-bound index is evaluated in the address expression's state. */
/*@ requires \initialized(\let index = 0; &value.units[index]);
  @ assigns \nothing;
  @ ensures \result == 0;
  @*/
int let_first_index(struct nested value)
{
  return 0;
}

/*@ assigns \nothing; ensures \result == 0; */
int use_let_first_index(void)
{
  struct nested value;
  value.units[0] = 3;
  return let_first_index(value);
}

/* Recursive initialization retains both array dimensions and their bounds. */
/*@ requires \initialized(&value);
  @ assigns \nothing;
  @ ensures \result == value.cells[1][1];
  @*/
int read_matrix(struct matrix value)
{
  return value.cells[1][1];
}

/*@ assigns \nothing; ensures \result == 4; */
int construct_matrix(void)
{
  struct matrix value = {{{1, 2}, {3, 4}}};
  return read_matrix(value);
}

/*@ assigns \nothing; */
int partial_matrix(void)
{
  struct matrix value;
  value.cells[0][0] = 1;
  value.cells[0][1] = 2;
  value.cells[1][0] = 3;
  return read_matrix(value);
}

/*@ requires \initialized(&value.cells[row][column]);
  @ assigns \nothing;
  @ ensures \result == 0;
  @*/
int matrix_index(struct matrix value, int row, int column)
{
  return 0;
}

/*@ assigns \nothing; ensures \result == 0; */
int partial_matrix_cell(void)
{
  struct matrix value;
  value.cells[1][1] = 4;
  return matrix_index(value, 1, 1);
}

/*@ assigns \nothing; */
int missing_matrix_cell(void)
{
  struct matrix value;
  value.cells[1][1] = 4;
  return matrix_index(value, 1, 0);
}

/*@ assigns \nothing; */
int after_matrix_row(void)
{
  struct matrix value = {{{1, 2}, {3, 4}}};
  return matrix_index(value, 2, 0);
}

/*@ assigns \nothing; */
int after_matrix_column(void)
{
  struct matrix value = {{{1, 2}, {3, 4}}};
  return matrix_index(value, 0, 2);
}

/*@ assigns \nothing; */
void outside_matrix(struct matrix value)
{
  struct matrix complete = {{{1, 2}, {3, 4}}};
  value = complete;
  //@ check invalid_matrix_row: \initialized(&value.cells[2][0]);
  //@ check invalid_matrix_column: \initialized(&value.cells[0][2]);
}

/*@ assigns \nothing; ensures \result.first == 1; ensures \result.second == 4; */
struct pair complete_result(void)
{
  struct pair value = {1, 4};
  return value;
}

/* Callers assume a structure call result (without union) fully initialized;
   with -rte-initialized the callee proves each field at its return
   (partial_result's return is the unproved obligation, not
   partial_returned_expression). */
/*@ assigns \nothing; */
int returned_expression(void)
{
  return read_pair(complete_result());
}

/*@ assigns \nothing; ensures \result.first == 1; */
struct pair partial_result(void)
{
  struct pair value;
  value.first = 1;
  return value;
}

/*@ assigns \nothing; */
int partial_returned_expression(void)
{
  return read_pair(partial_result());
}
