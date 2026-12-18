(**************************************************************************)
(*                                                                        *)
(*  SPDX-License-Identifier LGPL-2.1                                      *)
(*  Copyright (C)                                                         *)
(*  CEA (Commissariat à l'énergie atomique et aux énergies alternatives)  *)
(*                                                                        *)
(**************************************************************************)

(* Raise the default minor heap from OCaml's 256 Ki-word (2 MiB) baseline to
   1 Mi words (8 MiB on 64-bit) so short-lived terms/maps die in the minor heap,
   without overriding an explicit OCAMLRUNPARAM=s=... setting. *)
let has_ocamlrunparam_minor_heap () =
  match Sys.getenv_opt "OCAMLRUNPARAM" with
  | None -> false
  | Some params ->
    params
    |> String.split_on_char ','
    |> List.exists (fun opt ->
        String.length opt >= 2 && opt.[0] = 's' && opt.[1] = '=')

let () =
  if not (has_ocamlrunparam_minor_heap ()) then
    let gc_params = Gc.get () in
    let default_minor_heap_words = 1 lsl 20 in
    if gc_params.Gc.minor_heap_size < default_minor_heap_words then
      Gc.set { gc_params with Gc.minor_heap_size = default_minor_heap_words }

let () = Printexc.record_backtrace true
