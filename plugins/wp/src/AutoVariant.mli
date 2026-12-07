(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

(** Untrusted syntactic loop variant synthesis for canonical loops.
    Synthesized variants are still discharged soundly by WP. *)

val synthesize : Cil_types.kernel_function -> Cil_types.stmt -> Cil_types.term option
