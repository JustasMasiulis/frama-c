(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

(** Sound simplifier for monotonic boolean initialization maps:
    if [m[p] = true] and [m' = m[k <- true]], then [m'[p] = true]
    without requiring [separated(p, k)]. *)

val simplifier : Lang.simplifier
