import QromOT.Efficiency.Simulator.State

/-! # Passive simulator state and the controller's single selected state codec -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows sendCoins)

variable (P : Params)

def checks {X : Type} (D : Fields P) (c : BitCode X) : BitCode (P.Check → X) :=
  (c.pi (Fintype.card P.Check)).transfer (Equiv.arrowCongr D.checks (Equiv.refl _))

def fresh (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail) :
    BitCode (PassiveCoins H) :=
  ((nonce P).prod (P.seedCode.prod (D.outSeed.prod ((sendCoins P T).prod
    ((rows P (both tail)).prod (checks P D (both zmod2Code))))))).transfer {
    toFun s := (s.n,s.ρ,s.ab,s.sc,s.tl,s.W)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

def view (D : Fields P) : BitCode (PassiveView P) :=
  ((flight1Code P).prod ((packetCode P).prod ((digestCode P).prod
    (P.seedCode.prod ((checks P D (both zmod2Code)).prod (D.outSeed.prod P.outSaltCode)))))).transfer {
    toFun s := (s.f1,s.L,s.h,s.ρ,s.tg,s.ab,s.ζ)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

private def passiveField : Fin 6 → Type := ![Unit, Unit, Unit, P.Choice, P.Choice × P.Pairs, P.Choice × P.Pairs]

private def passiveEquiv : PassiveRuntime.Phase P ≃ Σ i, passiveField P i where
  toFun
    | .keys => ⟨0,()⟩
    | .response => ⟨1,()⟩
    | .correction => ⟨2,()⟩
    | .payload u => ⟨3,u⟩
    | .finish u y => ⟨4,(show P.Choice × P.Pairs from (u,y))⟩
    | .done u y => ⟨5,(show P.Choice × P.Pairs from (u,y))⟩
  invFun
    | ⟨⟨0,_⟩,_⟩ => .keys
    | ⟨⟨1,_⟩,_⟩ => .response
    | ⟨⟨2,_⟩,_⟩ => .correction
    | ⟨⟨3,_⟩,u⟩ => .payload u
    | ⟨⟨4,_⟩,x⟩ =>
      let v : P.Choice × P.Pairs := x
      .finish v.1 v.2
    | ⟨⟨5,_⟩,x⟩ =>
      let v : P.Choice × P.Pairs := x
      .done v.1 v.2
    | ⟨⟨k + 6,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ⟨i,x⟩
    fin_cases i
    · cases x; rfl
    · cases x; rfl
    · cases x; rfl
    · rfl
    · cases x; rfl
    · cases x; rfl

def passiveStage (D : Fields P) : BitCode (PassiveRuntime.Phase P) :=
  let pair := (choice P).prod (pairs P D)
  (BitCode.tagged (F := passiveField P) (Fin.cases BitCode.unit (Fin.cases BitCode.unit
    (Fin.cases BitCode.unit (Fin.cases (choice P) (Fin.cases pair
    (Fin.cases pair (fun j => nomatch j)))))))).transfer (passiveEquiv P)

def active (D : Fields P) : BitCode (PassiveRuntime.Active P) :=
  ((view P D).prod (passiveStage P D)).transfer {
    toFun s := (s.v,s.phase)
    invFun s := ⟨s.1,s.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

private def honestField (H : RowHiding P) : Fin 2 → Type := ![PassiveCoins H, PassiveRuntime.Active P]

private def honestEquiv (H : RowHiding P) : PassiveRuntime.Memory H ≃ Σ i, honestField P H i where
  toFun
    | .fresh c => ⟨0,c⟩
    | .active s => ⟨1,s⟩
  invFun
    | ⟨⟨0,_⟩,c⟩ => .fresh c
    | ⟨⟨1,_⟩,s⟩ => .active s
    | ⟨⟨k + 2,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

def honestMemory (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail) :
    BitCode (PassiveRuntime.Memory H) :=
  (BitCode.tagged (F := honestField P H) (Fin.cases (fresh P T D tail)
    (Fin.cases (active P D) (fun j => nomatch j)))).transfer (honestEquiv P H)

abbrev StateAt (H : RowHiding P) (C : Finset (Fin 2)) : Type :=
  if C = ∅ then PassiveRuntime.Memory H
  else if C = {0} then SenderRuntime.Memory P
  else if C = {1} then ReceiverRuntime.Memory P
  else Option (FS.Message P) × Option (FS.Message P)

def codeAt (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail)
    (C : Finset (Fin 2)) : BitCode (StateAt P H C) :=
  if h₀ : C = ∅ then (honestMemory P T D tail).transfer (Equiv.cast (ite_eq_left h₀))
  else if hs : C = {0} then (senderMemory P T D).transfer (Equiv.cast (by simp [StateAt,hs]))
  else if hr : C = {1} then (receiverMemory P T D).transfer (Equiv.cast (by simp [StateAt,hr]))
  else (mail P D).transfer (Equiv.cast (by simp [StateAt,h₀,hs,hr]))

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

theorem state_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : RowHiding P) (k : ℕ) (C : Finset (Fin 2)) :
    ((Quantum.GlobalPort.routeAccess (CertifiedSimLowerController.controller sid encS keyS cfg H)) k C).State =
      StateAt P H C := by
  change ((CertifiedSimBudget.controller sid encS keyS cfg H).machine k C).State = _
  unfold CertifiedSimBudget.controller StateAt
  by_cases h₀ : C = ∅
  · simp only [h₀,ite_true]
    rfl
  by_cases hs : C = {0}
  · simp only [hs,ite_true]
    rfl
  by_cases hr : C = {1}
  · simp only [hr,ite_true]
    rfl
  · simp only [h₀,hs,hr,ite_false]
    rfl

def nativeCode (T : TapeFields P) (D : Fields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    {H : RowHiding P} (tail : BitCode H.Tail) (k : ℕ) (C : Finset (Fin 2)) :
    BitCode ((Quantum.GlobalPort.routeAccess (CertifiedSimLowerController.controller sid encS keyS cfg H)) k C).State :=
  (codeAt P T D tail C).transfer (Equiv.cast (state_eq P sid encS keyS cfg H k C))

end QromOT.BatchOT.Global.SimQPT
