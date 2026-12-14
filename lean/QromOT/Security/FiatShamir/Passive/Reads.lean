import QromOT.Security.FiatShamir.FSPatchOracle

/-! # Compact passive adapter with a single prescribed challenge answer -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open ReceiverExchange (InnerL InnerSpec OuterRep)
open PassiveExchange (Prefix Ready ReadyWith Stage)
open ChallengePatch (Patch)
variable {P : Params}

abbrev OL (P : Params) := Sum.elim (Port.Lend (X := P.Flight1) (bits P.Flight1) P.wb) (ChallengePatch.L P)
abbrev OR (P : Params) := Port.Reply (fun _ : P.Flight1 => BitVec P.wb) ⊕ₒ ChallengePatch.E P
abbrev Ports (P : Params) (W : Type) := QPorts W (Sum.elim (InnerL P) (OL P)) (InnerSpec P ⊕ₒ OR P)
abbrev Controller (P : Params) := QMachine Empty (Sum.elim (InnerL P) (OL P)) (InnerSpec P ⊕ₒ OR P)
  (CutLend P) (netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P))
abbrev Small (P : Params) := ReadyWith P (Patch P)
abbrev Cache (P : Params) := Option (Small P)

def pass {V : Type} : (q : _) → ProbOracleComp (Ports P V) (ReceiverExchange.Ports P V q)
  | .inl op => ProbOracleComp.query (spec := Ports P V) (.inl op)
  | .inr ⟨i,w⟩ => ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inl i,w⟩)

def inner {V α : Type} (p : ProbOracleComp (ReceiverExchange.Ports P V) α) : ProbOracleComp (Ports P V) α :=
  ProbOracleComp.simulate pass p

def install {V : Type} : Option (Prefix P) → ProbOracleComp (Ports P V) (Small P)
  | none => pure ⟨none,none,.keys,none,none⟩
  | some p => do
    let d ← ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inl (.read p.keys)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)
    return ⟨some ((d,p.digest),p.challenge),some p,.keys,none,none⟩

def prepare {V : Type} : Cache P → ProbOracleComp (Ports P V) (Small P)
  | some s => pure s
  | none => do
    let p ← inner (PassiveExchange.fetch PassiveExchange.deliverCall)
    install p

def net : (q : Query P) → Small P → ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Small P)
  | .deliver i,s => inner (PassiveExchange.deliveryWith PassiveExchange.deliverCall i s)
  | .read i,s => pure (.inr (if i = 0 then s.fromSender else s.fromReceiver),s)
  | .inject _ _,s => pure (.inr none,s)
  | .main,s => inner (do
    let _ ← ReceiverExchange.wireCall (.ro .mainQuery) Function.Embedding.inr
    return (.inr none,s))
  | .bind,s => inner (do
    let _ ← ReceiverExchange.wireCall (.ro .bindQuery) Function.Embedding.inr
    return (.inr none,s))
  | .first,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr ⟨.inr (.inl (.query (fun _ => false))),Function.Embedding.inr⟩)
    return (.inr none,s)
  | .challenge,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr ⟨.inr (.inr s.hashes),Function.Embedding.inr⟩)
    return (.inr none,s)

def cached (q : Query P) (c : Cache P) : ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Cache P) := do
  let s ← prepare c
  let (r,t) ← net q s
  return (r,some t)

def controller (P : Params) : Controller P where
  State := Cache P
  init := pure none
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => cached q

variable [Nonempty P.Seed]
abbrev tables (P : Params) [Nonempty P.Seed] := Compact.Parallel.pair (Oracles.firstTable P) (ChallengePatch.fused P)
abbrev compressed (P : Params) [Nonempty P.Seed] := Compact.Parallel.pair (Oracles.firstCompressed P) (ChallengePatch.compressed P)
abbrev tab := Compact.Parallel.keepRight (tables P) (InnerL P) (InnerSpec P)
abbrev backend := Compact.Parallel.keepRight (compressed P) (InnerL P) (InnerSpec P)
abbrev withTables := (controller P).comp tab
abbrev withCompressed := (controller P).comp backend

theorem oracles : Compact.RunEq (compressed P) (tables P) :=
  Compact.Parallel.congr (fun Z ψ => run_compressed_eq_table (decode P.Flight1) (Oracles.firstEnc P) Z ψ)
    ChallengePatch.run

theorem switch {OF ι : Type} [Wires OF] {LP EP : ι → Type}
    (K : Compact.Parallel.Closed OF (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) :
    Compact.RunEq (((withCompressed (P := P)).liftRight LP EP).comp K) ((withTables.liftRight LP EP).comp K) := by
  intro W Ref α _ _ _ Z ψ
  rw [QMachine.liftRight_comp,QMachine.liftRight_comp]
  exact (QMachine.run_comp_assoc _ _ _ Z ψ).trans
    ((Compact.RunEq.comp (Compact.Interchange.lifted_congr LP EP (compressed P) K oracles)
      ((controller P).liftRight LP EP) Z ψ).trans (QMachine.run_comp_assoc _ _ _ Z ψ).symm)

end QromOT.BatchOT.FS.PassiveReads
