import QromOT.Grouped.EightTranscript

/-! # Triggering the receiver simulator and revealing just the selected messages -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {S : Suite}

namespace Transcript
variable (T : S.Book) (t : Split.Local S)
  {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)


def response (k : S.KeysMsg) := Split.responseAt T t.s k t.h t.noise

def recovered (k : S.KeysMsg) (u : Correction S.n) :=
  Split.recover (S := S) (response T t k).2 u

def strategy : Strategy S where
  first k := (response T t k).1
  last k M u := Split.payloadAt T t.s.ζ (response T t k).2 u t.pads
    (fun j => M j (recovered T t k u j))

def visible := switch T (fun k => Split.install T (response T t k).1.1 t.h)

def toIdeal (x : Log S) : Split.Local S :=
  {t with
   inbox := x.inbox,outbox := outbox (strategy T t) x.stage
   phase := match x.stage with
     | .initial _ => .start
     | .replied k _ => .ready (response T t k).2
     | .finished .. => .done}

def toOT (x : Log S) : IdealState S :=
  match x.stage with
  | .initial p | .replied _ p => {pairs := p}
  | .finished k M u =>
    {pairs := some M,choice := some (recovered T t k u),delivered := true}

def Good (x : Log S) (code : Sim.Code S (Split.Result S)) (y : Option S.Message × Log S) :=
  ∃ g', Sim.Executes sid {1} (toOT T t x,g) code (y.1,toIdeal T t y.2) (toOT T t y.2,g') ∧
    localTable sid g' = visible T t y.2 ∧ ForeignEq sid g' g

theorem keys_ideal (p : Option S.InputPairs) (k : S.KeysMsg) (ht : localTable sid g = T) :
    let x : Log S := ⟨.initial p,some (.keys k)⟩
    Good T t sid g x (Split.tick (toIdeal T t x)) (tick (strategy T t) x) := by
  subst T
  let x : Log S := ⟨.initial p,some (.keys k)⟩
  refine ⟨_,Split.respond_ideal sid g (toIdeal (localTable sid g) t x) (toOT (localTable sid g) t x) k rfl rfl,
    Split.written _ _ _ _,(ForeignEq.refl _ _).private_write _⟩


theorem payload_write (L : Body S.G) (h : Digest) (ζ : Salt) (b : Rows S.G)
    (u : Correction S.n) (pads v : Fin S.n → Msg) :
    Split.payloadAt (Split.install T L h) ζ b u pads v = Split.payloadAt T ζ b u pads v := by
  simp only [Split.payloadAt,table,Split.other T L h (p := .output) (by decide)]

theorem payload_ideal (k : S.KeysMsg) (M : S.InputPairs) (u : Correction S.n)
    (ht : localTable sid g = Split.install T (response T t k).1.1 t.h) :
    let x : Log S := ⟨.replied k (some M),some (.correction u)⟩
    Good T t sid g x (Split.tick (toIdeal T t x)) (tick (strategy T t) x) := by
  let x : Log S := ⟨.replied k (some M),some (.correction u)⟩
  have a := Split.extract_ideal sid g (toIdeal T t x) (response T t k).2 u M
  dsimp only at a
  rw [ht,payload_write] at a
  exact ⟨g,a,ht,ForeignEq.refl _ _⟩

theorem tick_ideal (x : Log S) (ht : localTable sid g = visible T t x) :
    Good T t sid g x (Split.tick (toIdeal T t x)) (tick (strategy T t) x) := by
  rcases x with ⟨a,v⟩
  cases a with
  | initial p =>
    cases v with
    | none => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | keys k => exact keys_ideal T t sid g p k ht
      | _ => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | replied k p =>
    cases v with
    | none => cases p <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | correction u =>
        cases p with
        | none =>
          let x : Log S := ⟨.replied k none,some (.correction u)⟩
          exact ⟨g,Split.defer sid g (toIdeal T t x) (response T t k).2 u,ht,ForeignEq.refl _ _⟩
        | some M => exact payload_ideal T t sid g k M u ht
      | _ => cases p <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | finished => exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩

theorem net_ideal (x : Log S) (q : S.Schedule) (ht : localTable sid g = visible T t x) :
    Good T t sid g x (Split.step q (toIdeal T t x)) (network (strategy T t) q x) := by
  cases q with
  | read i => fin_cases i <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | deliver i =>
    fin_cases i
    · exact tick_ideal T t sid g x ht
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | inject i v =>
    fin_cases i
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    · exact tick_ideal T t sid g {x with inbox := some v} ht

def states (x : Log S) (g : State Sid S.Value) := (toIdeal T t x,toOT T t x,g)

theorem implements_ideal :
    Implements sid {1} (plainIdeal sid {1} Split.step) (visible T t)
      (action (strategy T t))
      (fun x m => m = states T t x m.2.2 ∧ localTable sid m.2.2 = visible T t x) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,b,g⟩ ⟨h,hg⟩
    rw [h]
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · let y := action (strategy T t) (.inl (j,u)) x
      refine ⟨states T t y.2 g,?_,⟨rfl,?_⟩,ForeignEq.refl _ _⟩ <;>
        rcases x with ⟨a,v⟩ <;> cases a with
        | initial p => cases p <;> fin_cases j <;> cases u <;> first | rfl | exact hg
        | replied k p => cases p <;> fin_cases j <;> cases u <;> first | rfl | exact hg
        | finished => fin_cases j <;> cases u <;> first | rfl | exact hg
    · exact ⟨_,rfl,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
    · obtain ⟨g',ha,hb,hc⟩ := net_ideal T t sid g x q hg
      refine ⟨states T t (network (strategy T t) q x).2 g',?_,⟨rfl,hb⟩,hc⟩
      dsimp only [plainIdeal,states,action]
      unfold Sim.Executes at ha
      rw [ha,PMF.pure_map]
  · rintro c w x ⟨m,b,g⟩ ⟨h,hg⟩ hc
    rw [h]
    exact ⟨⟨rfl,(preserved sid g {1} c hc w).trans hg⟩,rfl⟩

end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
