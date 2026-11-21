open Frama_c_kernel
open Wp
open Lang

let check_branch pool =
  let open Conditions in
  let x = F.e_var (F.fresh pool Qed.Logic.Int) in
  let guard = Cint.range Ctypes.UInt8 x in
  let expected = F.p_and (F.p_leq F.e_zero x) (F.p_leq x (F.e_int 255)) in
  let yes = sequence [step (Have (F.p_equal x F.e_zero))] in
  let no = sequence [step (Have (F.p_lt x F.e_zero))] in
  let s = step (Branch(guard,yes,no)) in
  let seq = sequence [s], F.p_false in
  index seq;
  let tactic = TacUnfold.tactical in
  Stdlib.Fun.protect ~finally:(fun () -> tactic#reset) (fun () ->
      tactic#reset;
      TacUnfold.require_local tactic;
      let feedback = new ProofScript.console ~pool ~title:"Branch test" in
      match tactic#select feedback (Tactical.Clause (Step s)) with
      | Applicable apply ->
        begin match apply seq with
          | [_,(hs,g)] when F.eqp g F.p_false ->
            begin match list hs with
              | [{condition=Branch(p,a,b); _}]
                when F.eqp p expected && a == yes && b == no -> ()
              | _ -> Kernel.abort "Exact unfold changed the branch sequences or guard"
            end
          | _ -> Kernel.abort "Exact unfold changed the goal"
        end
      | _ -> Kernel.abort "Exact unfold rejected a branch guard")

let run () =
  let setup = { Factory.default with cint = Cint.Machine } in
  let model = Factory.instance setup (Driver.load_driver ()) in
  WpContext.on_context (model,WpContext.Global) (fun () ->
      let pool = F.pool () in
      Lang.local ~pool check_branch pool) ()

let () = Boot.Main.extend run
