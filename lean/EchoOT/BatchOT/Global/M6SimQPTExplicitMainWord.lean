import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverWords
import EchoOT.BatchOT.Global.M6SimQPTReadEntry

/-! # Exact main-read word on all replies to the explicit receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact SessionRouting GlobalLayout
open BasisGates M6SimQPT M6HonestQPTOrder

variable {P : Params} {Sid : Type} [Session Sid] (d : Defaults P) (sid : Sid)
    (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem explicit_main_entry (x : P.Addr) :
    (fun v => entryWord ⟨x,v⟩) <$> lowerRuntime sid w lend pos limit (readMain d sid x) =
    (fun b => addrWord x ++ normalizeMain d.table x b) <$>
      (List.ofFn <$> lowerRuntime sid w lend pos limit (ReceiverRuntime.readNative sid .main (code P.Addr x))) := by
  unfold readMain
  simp only [bind_pure_comp, lowerRuntime_map, Functor.map_map]
  exact congrArg (fun f => f <$> lowerRuntime sid w lend pos limit
    (ReceiverRuntime.readNative sid .main (code P.Addr x))) (funext (entryWord_eq d.table x))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
