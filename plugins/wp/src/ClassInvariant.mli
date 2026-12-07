(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

(** Automatic enforcement of ACSL [type invariant] declarations on C++
    member functions (functions whose first formal parameter is [this : C*]).
    Controlled by [-wp-class-invariants]. *)

val ensure : Cil_types.kernel_function -> unit
val ensure_all : unit -> unit
