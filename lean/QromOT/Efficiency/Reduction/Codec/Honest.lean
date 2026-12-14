import QromOT.Efficiency.Reduction.Codec.Sender
import QromOT.Efficiency.Simulator.HonestState
import QromOT.Efficiency.Reduction.HonestMachine

/-! # Fixed-width private state of the honest reduction -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open QromOT.BatchOTq.Compact.PassiveReduction (Coins Writes Warm State)
open QromOT.BatchOTq.Passive (RPh SPh)
open HonestQPTState (TapeFields rows sendCoins)
open SimQPT (nonce digestCode both checks flight view)

variable (P : Params)

def challenge (matrix : BitCode P.RowPub) : BitCode (CorruptSender.Lattice.Challenge P) :=
  rows P (matrix.prod P.keyCode)

def honestCoins (T : TapeFields P) (D : Fields P) {H : RowHiding P}
    (tail : BitCode H.Tail) : BitCode (Coins H) :=
  ((nonce P).prod ((rows P zmod2Code).prod ((rows P T.keygen).prod
    ((rows P (both P.keyCode)).prod (P.seedCode.prod (D.outSeed.prod
    ((sendCoins P T).prod ((rows P (both tail)).prod ((choice P).prod
      ((checks P D (both zmod2Code)).prod (pairs P D))))))))))).transfer {
    toFun d := (d.n,d.b,d.kc,d.K,d.ρ,d.ab,d.sc,d.tl,d.c,d.W,d.U)
    invFun d := by
      obtain ⟨n,b,kc,K,r,ab,sc,tl,c,W,U⟩ := d
      exact ⟨n,b,kc,K,r,ab,sc,tl,c,W,U⟩
    left_inv := by intro d; cases d; rfl
    right_inv := by intro d; rfl }

def honestWrites (matrix : BitCode P.RowPub) : BitCode (Writes P) :=
  ((nonce P).prod ((rows P zmod2Code).prod ((rows P (both P.keyCode)).prod
    (challenge P matrix)))).transfer {
    toFun d := (d.n,d.b,d.K,d.ch)
    invFun d := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2⟩
    left_inv := by intro d; cases d; rfl
    right_inv := by intro d; rfl }

def rPhaseField : Fin 6 → Type := ![Unit,Unit,Unit,Unit,P.Output,Unit]

def rPhaseEquiv : RPh P ≃ Σ i, rPhaseField P i where
  toFun
    | .start => ⟨0,()⟩
    | .wait2 => ⟨1,()⟩
    | .wait4 => ⟨2,()⟩
    | .wait6 => ⟨3,()⟩
    | .done x => ⟨4,x⟩
    | .aborted => ⟨5,()⟩
  invFun
    | ⟨⟨0,_⟩,_⟩ => .start
    | ⟨⟨1,_⟩,_⟩ => .wait2
    | ⟨⟨2,_⟩,_⟩ => .wait4
    | ⟨⟨3,_⟩,_⟩ => .wait6
    | ⟨⟨4,_⟩,x⟩ => .done x
    | ⟨⟨5,_⟩,_⟩ => .aborted
    | ⟨⟨k+6,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> first | exact (by cases x; rfl) | rfl

def rPhaseSlots (D : Fields P) : (i : Fin 6) → BitCode (rPhaseField P i) :=
  Fin.cases BitCode.unit (Fin.cases BitCode.unit (Fin.cases BitCode.unit
    (Fin.cases BitCode.unit (Fin.cases (output P D) (Fin.cases BitCode.unit (fun i => nomatch i))))))

def rPhase (D : Fields P) : BitCode (RPh P) :=
  (BitCode.tagged (rPhaseSlots P D)).transfer (rPhaseEquiv P)

def sPhase : BitCode SPh :=
  (BitCode.fin 4 2 (by decide)).transfer {
    toFun := fun | .wait1 => 0 | .wait3 => 1 | .wait5 => 2 | .done => 3
    invFun := ![.wait1,.wait3,.wait5,.done]
    left_inv := by intro x; cases x <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def honestWarm (D : Fields P) : BitCode (Warm P) :=
  let optFlight := option (flight P D)
  let optChoice := option (choice P)
  let optPairs := option (pairs P D)
  ((view P D).prod (optChoice.prod (optPairs.prod (optChoice.prod (optPairs.prod
    ((rPhase P D).prod (sPhase.prod (optFlight.prod optFlight)))))))).transfer {
    toFun w := (w.view,w.corr,w.pad,w.σ,w.msgs,w.rph,w.sph,w.rout,w.sout)
    invFun w := by
      obtain ⟨v,c,p,s,m,rph,sph,ro,so⟩ := w
      exact ⟨v,c,p,s,m,rph,sph,ro,so⟩
    left_inv := by intro w; cases w; rfl
    right_inv := by intro w; rfl }

def sumCode {A B : Type} (a : BitCode A) (b : BitCode B) : BitCode (A ⊕ B) :=
  (BitCode.tagged (F := ![A,B]) (Fin.cases a (Fin.cases b (fun i => nomatch i)))).transfer {
    toFun := fun | .inl x => ⟨0,x⟩ | .inr y => ⟨1,y⟩
    invFun := fun ⟨i,x⟩ => Fin.cases (motive := fun i => (![A,B] : Fin 2 → Type) i → A ⊕ B)
      Sum.inl (Fin.cases Sum.inr (fun i => nomatch i)) i x
    left_inv := by intro x; cases x <;> rfl
    right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl }

def honestInner (T : TapeFields P) (D : Fields P) {H : RowHiding P}
    (tail : BitCode H.Tail) (matrix : BitCode P.RowPub) : BitCode (State H) :=
  sumCode (honestCoins P T D tail) ((honestWrites P matrix).prod (honestWarm P D))

def prefixRecord (D : Fields P) : BitCode (FS.PassiveExchange.Prefix P) :=
  ((flight1Code P).prod ((digestCode P).prod (P.seedCode.prod (flight4 P D)))).transfer {
    toFun p := (p.keys,p.digest,p.challenge,p.reply)
    invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by intro p; rfl }

def prefixStage : BitCode FS.PassiveExchange.Stage :=
  (BitCode.fin 3 2 (by decide)).transfer {
    toFun := fun | .keys => 0 | .response => 1 | .rest => 2
    invFun := ![.keys,.response,.rest]
    left_inv := by intro x; cases x <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl }

def prefixPatch : BitCode (FS.ChallengePatch.Patch P) :=
  option (((digestCode P).prod (digestCode P)).prod P.seedCode)

def passiveFront (D : Fields P) : BitCode (FS.PassiveReads.Cache P) :=
  let msg := option (message P D)
  option (((prefixPatch P).prod ((option (prefixRecord P D)).prod (prefixStage.prod (msg.prod msg)))).transfer {
    toFun v := (v.hashes,v.prefixData,v.stage,v.fromSender,v.fromReceiver)
    invFun v := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2⟩
    left_inv := by intro v; cases v; rfl
    right_inv := by intro v; rfl })

def honestPrefix (T : TapeFields P) (D : Fields P) {H : RowHiding P}
    (tail : BitCode H.Tail) (matrix : BitCode P.RowPub) :
    BitCode (CertifiedFixed.HonestPublicState H) :=
  (honestInner P T D tail matrix).prod (passiveFront P D)

theorem honestPrefix_width (T : TapeFields P) (D : Fields P) {H : RowHiding P}
    (tail : BitCode H.Tail) (matrix : BitCode P.RowPub) :
    (honestPrefix P T D tail matrix).width =
      (honestInner P T D tail matrix).width + (passiveFront P D).width := rfl

variable {P}

def honestStart {H : RowHiding P} (d : Coins H) : CertifiedFixed.HonestPublicState H := (.inl d,none)

theorem honestPrefix_dec_start (T : TapeFields P) (D : Fields P) {H : RowHiding P}
    (tail : BitCode H.Tail) (matrix : BitCode P.RowPub) (d : Coins H) :
    (honestPrefix P T D tail matrix).dec ((honestPrefix P T D tail matrix).enc (honestStart d)) =
      some (honestStart d) := BitCode.dec_enc _ _

end QromOT.BatchOT.Global.CertifiedFixedCodec
