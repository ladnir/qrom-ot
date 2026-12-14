import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Key.Memory

/-! # The FS receiver computed using bounded reads of four independent domains -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
variable {P : Params}

abbrev ExtraL (P : Params) := Sum.elim (Port.Lend (X := P.Flight1) (bits P.Flight1) P.wb)
  (Port.Lend (X := Digests P) (bits (Digests P)) (bits P.Seed))
abbrev ExtraR (P : Params) := Port.Reply (fun _ : P.Flight1 => BitVec P.wb) ⊕ₒ Port.Reply (fun _ : Digests P => P.Seed)
abbrev FourL (P : Params) := Sum.elim (Compact.RoutedLend P) (ExtraL P)
abbrev FourR (P : Params) := Compact.RoutedReply P ⊕ₒ ExtraR P
abbrev FourPorts (P : Params) (V : Type) := QPorts V (FourL P) (FourR P)
abbrev Write (P : Params) := (a : P.Addr) → Option (P.Val a)

def firstRead {V : Type} (K : P.Flight1) : ProbOracleComp (FourPorts P V) (BitVec P.wb) :=
  ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inr (.inl (.read K)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)
def challengeRead {V : Type} (a : Digests P) : ProbOracleComp (FourPorts P V) P.Seed :=
  ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inr (.inr (.read a)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)
def bindRead {V : Type} (L : P.Packet) : ProbOracleComp (FourPorts P V) (BitVec P.wb) :=
  ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inl (.inr (.read L)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

/-- Service reads at the programmed public-key cells locally, passing all
other reads to the backend. Coherent queries apply the same partial write. -/
def core {V : Type} (w : Write P) : (q : _) → ProbOracleComp (FourPorts P V) (ROPorts P V q)
  | .inl op => ProbOracleComp.query (spec := FourPorts P V) (.inl op)
  | .inr ⟨.mainRead x,e⟩ => match w x with
    | some v => pure v
    | none => ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inl (.inl (.read x)),e⟩)
  | .inr ⟨.bindRead p,e⟩ => ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inl (.inr (.read p)),e⟩)
  | .inr ⟨.mainQuery,e⟩ => do
    let _ ← ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inl (.inl (.query (fun x => (w x).isSome))),e⟩)
    ProbOracleComp.query (spec := FourPorts P V)
      (.inl ⟨_,e,.unitary (xorGate (Compact.writeAnswer (Compact.mainEnc P) (decode P.Addr) w))⟩)
  | .inr ⟨.bindQuery,e⟩ => ProbOracleComp.query (spec := FourPorts P V) (.inr ⟨.inl (.inr (.query (fun _ => false))),e⟩)

def tickQ [Nonempty P.Table] {V : Type} (w : Write P) (start : Bool) (s : Memory P) :
    ProbOracleComp (FourPorts P V) (Option (Message P) × Memory P) :=
  tick firstRead bindRead challengeRead (fun r f => ProbOracleComp.simulate (core w) (receiverOnQ r f)) start s

abbrev readMachine {ι V : Type} {I : ι → Type} (M : Machine I (FourPorts P V)) (w : Write P) :
    Machine I (ROPorts P V) where
  State := M.State
  init := M.init
  handle q t := M.runFrom (core w q) t

theorem run_core {ι V β : Type} {I : ι → Type} (M : Machine I (FourPorts P V)) (w : Write P)
    (p : ProbOracleComp (ROPorts P V) β) (t : M.State) :
    M.runFrom (ProbOracleComp.simulate (core w) p) t = (readMachine M w).runFrom p t := by
  have h := Machine.runFrom_simulate_left M (readMachine M w) id (core w)
    (fun q => ProbOracleComp.query q) (fun q s => by rw [ProbOracleComp.simulate_query_self,Prod.map_id,id_map]; rfl) p t
  simpa only [ProbOracleComp.simulate_query_self,Prod.map_id,id_map,id_eq] using h

abbrev Reg := (Empty ⊕ Empty) ⊕ (Empty ⊕ Empty)
variable [Nonempty P.Table] [Nonempty P.Seed]

theorem answers (O : Type) {L V : Type} (e : (O ⊕ Reg) ⊕ L ↪ V) (w : Write P)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) :
    AnswersReads (readMachine ((Oracles.tables P).below O e) w) (fun a => (w a).getD (T a)) G ((T,G),H.first,H.challenge) := by
  constructor
  · intro x emb
    change ((Oracles.tables P).below O e).runFrom (core w (.inr ⟨.mainRead x,emb⟩)) _ = _
    cases hw : w x <;> simp only [core,hw] <;> rfl
  · intro p emb
    rfl

theorem run_tickQ (O : Type) {L V : Type} (e : (O ⊕ Reg) ⊕ L ↪ V) (w : Write P) (T : P.Table)
    (G : P.BindTable) (H : Hashes P) (start : Bool) (s : Memory P) :
    ((Oracles.tables P).below O e).runFrom (tickQ w start s) ((T,G),H.first,H.challenge) =
      pure (tickAt (fun a => (w a).getD (T a)) G H start s,((T,G),H.first,H.challenge)) := by
  let M := (Oracles.tables P).below O e
  let state := ((T,G),H.first,H.challenge)
  have read₁ (K : P.Flight1) : M.runFrom (firstRead K) state = pure (H.first K,state) := rfl
  have read₂ (p : P.Packet) : M.runFrom (bindRead p) state = pure (G p,state) := rfl
  have read₃ (d : Digests P) : M.runFrom (challengeRead d) state = pure (H.challenge d,state) := rfl
  have rx (r : RState P) (f : Flight P) : M.runFrom (ProbOracleComp.simulate (core w) (receiverOnQ r f)) state =
      pure (receiverOn (fun a => (w a).getD (T a)) G r f,state) :=
    (run_core M w _ _).trans (Sender.runFrom_receiverOnQ (answers O e w T G H) r f)
  change M.runFrom _ state = _
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | start =>
    cases start with
    | false => rfl
    | true =>
      unfold tickQ tick
      dsimp only
      erw [Machine.runFrom_bind,read₁,pure_bind,Machine.runFrom_pure]
      rfl
  | done => rfl
  | waiting lab =>
    cases fromS with
    | none => rfl
    | some m =>
      cases m <;> try rfl
      unfold tickQ tick
      erw [Machine.runFrom_bind,rx,pure_bind,Machine.runFrom_pure]
      rfl
  | checking d =>
    cases fromS with
    | none => rfl
    | some m =>
      cases m <;> try rfl
      cases c with
      | none => rfl
      | some choice =>
        unfold tickQ tick
        dsimp only [Option.isNone_some,Bool.false_eq_true,ite_false]
        erw [Machine.runFrom_bind,read₂,pure_bind,Machine.runFrom_bind,read₃,pure_bind,
          Machine.runFrom_bind,rx,pure_bind,Machine.runFrom_pure]
        rfl

open OracleComp (IsQueryBounded IsCostBounded)

private theorem double_cost {ι α : Type} {I : ι → Type} {z : OracleComp I α} {n : ℕ}
    (h : IsQueryBounded z n) : IsCostBounded (fun _ => 2) z (2 * n) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    exact (IsCostBounded.liftBind (cost := fun _ => 2) q cont _ ih).mono (by omega)

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem core_bound {V α : Type} (w : Write P) {p : ProbOracleComp (ROPorts P V) α}
    {n : ℕ} (hp : IsQueryBounded p n) :
    IsQueryBounded (ProbOracleComp.simulate (core w) p) (2 * n) := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine IsCostBounded.interpret (fun q => ?_) (double_cost hp)
  rcases q with n | op | ⟨i,e⟩
  · exact (isQueryBounded_sample (IsCostBounded.query (spec := unifSpec) n)).mono (by decide)
  · exact (IsCostBounded.query _).mono (by decide)
  · cases i with
    | mainQuery => exact (IsCostBounded.query _).bind (m := 1) fun _ => IsCostBounded.query _
    | mainRead x =>
      change IsQueryBounded (core w (.inr ⟨.mainRead x,e⟩)) 2
      cases hw : w x <;> simp only [core,hw] <;> first | exact .pure _ _ | exact (IsCostBounded.query _).mono (by decide)
    | bindRead | bindQuery => exact (IsCostBounded.query _).mono (by decide)

omit [Nonempty P.Seed] in
/-- Worst-case port operations per receiver activation, including the two FS lookups. -/
theorem tickQ_bound {V : Type} (w : Write P) (start : Bool) (s : Memory P) :
    IsQueryBounded (tickQ (V := V) w start s) (2 + 2 * Compact.ActiveReduction.reads P) := by
  have rx (r : RState P) (f : Flight P) := core_bound w (Compact.ActiveReduction.honest_bound (V := V) r f)
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | done => exact .pure _ _
  | start =>
    cases start with
    | false => exact .pure _ _
    | true =>
      exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)
  | waiting lab =>
    cases fromS with
    | none => exact .pure _ _
    | some m =>
      cases m <;> try exact .pure _ _
      exact ((rx _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)
  | checking d =>
    cases fromS with
    | none => exact .pure _ _
    | some m =>
      cases m <;> try exact .pure _ _
      cases c with
      | none => exact .pure _ _
      | some choice =>
        unfold tickQ tick
        dsimp only [Option.isNone_some,Bool.false_eq_true,ite_false]
        rename_i f
        have hb : IsQueryBounded (bindRead (V := V) f.1) 1 := IsCostBounded.query _
        have hc (a : Digests P) : IsQueryBounded (challengeRead (V := V) a) 1 := IsCostBounded.query _
        rw [show 2 + 2 * Compact.ActiveReduction.reads P = 1 + (1 + (2 * Compact.ActiveReduction.reads P + 0)) by omega]
        exact hb.bind (m := 1 + (2 * Compact.ActiveReduction.reads P + 0)) (fun h =>
          (hc (d,h)).bind (m := 2 * Compact.ActiveReduction.reads P + 0) fun ρ =>
            (rx _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _)

end QromOT.BatchOT.FS.KeyMemory
