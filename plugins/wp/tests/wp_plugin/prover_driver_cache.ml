open Frama_c_kernel

let run () =
  (* Alt-Ergo is a Frama-C dependency, unlike other provers. *)
  let prover = Option.get (Wp.Why3Env.lookup "alt-ergo") in
  let driver, _ = Wp.Why3Env.prover_driver prover in
  let repeated, _ = Wp.Why3Env.prover_driver prover in
  assert (driver == repeated);

  (* Reloading the environment must discard drivers bound to the old one. *)
  let library = Wp.Wp_parameters.Library.get () in
  let shared = Wp.Wp_parameters.Share.get_dir "why3" in
  Wp.Wp_parameters.Library.set (shared :: library);
  let reloaded, _ = Wp.Why3Env.prover_driver prover in
  assert (driver != reloaded);
  let repeated, _ = Wp.Why3Env.prover_driver prover in
  assert (reloaded == repeated);

  Wp.Wp_parameters.Library.set library;
  let restored, _ = Wp.Why3Env.prover_driver prover in
  assert (restored != driver && restored != reloaded);
  let repeated, _ = Wp.Why3Env.prover_driver prover in
  assert (restored == repeated);
  Kernel.feedback "Why3 prover drivers are reused and invalidated with their environment."

let () = Boot.Main.extend run
