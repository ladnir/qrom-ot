import QromOT.Grouped
import QromOT.Theorem
import QromOT.Efficiency.Execution.GlobalComp
import QromOT.Efficiency.Execution.WordClock
import QromOT.Efficiency.Execution.GlobalAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftCertificate

/-! # Four-way certified families: deployment, boundary, networks, profiles (spine, from FOUR-WAY-AUDIT.md Appendix A) -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-- Word presentation of the stamped grouped setup port (package P-SETUP). -/
abbrev SetupPort := Presentation
    (fun k => Stamped (Position Sid 2) ((E k).setupL k))
    (fun k => Stamped (Position Sid 2) (setupR (shape k)))

variable (port : SetupPort E)

def deployment : Computational.Global.Deployment 2 where
  position _ := Position Sid 2
  held _ := held sid 2
  owner _ := Position.party
  query k := Request (shape k).Value
  reply k := setupR (shape k)
  lend k := (E k).setupL
  port := port

def setup : Computational.Global.Setup (deployment E sid port) := fun k => (E k).setup

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev PartyPort := Presentation (fun k => (fun (_ : ℕ) => LP (batch k)) k)
    (fun k => partySpec 2 (BatchInput (batch k)) (OTOutput (batch k).Output))

variable (party : PartyPort)

def boundary : Boundary 2 where
  input k := BatchInput (batch k)
  output k := OTOutput (batch k).Output
  query := AQ
  reply := AR
  partyLend k _ := LP (batch k)
  controlLend := LA
  party := party
  control := external

def realNetwork : Network where
  query k := (shape k).Schedule
  reply k := Option (shape k).Message
  lend _ _ _ := Empty

def idealNetwork : Network where
  query k := Sim.Back (shape k)
  reply _ := Sim.Reply
  lend k := Sim.BackL (shape k)

def real : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork where
  reg k _ := (E k).Scratch
  protocol k := (E k).real sid (enc k) (key k)

def ideal : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork where
  reg _ _ := Empty
  protocol k := (E k).ideal sid

variable (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))

abbrev realRouted : RoutedPort (boundary (LA := LA) external party) realNetwork :=
  RoutedPort.withLending (boundary (LA := LA) external party) raw rwords
abbrev idealRouted : RoutedPort (boundary (LA := LA) external party) idealNetwork :=
  RoutedPort.withLending (boundary (LA := LA) external party) iraw iwords

abbrev source := Computational.Global.Profile.all (d := deployment E sid port)
  (realRouted (LA := LA) external party raw rwords)
abbrev target := Computational.Global.Profile.all (d := deployment E sid port)
  (idealRouted (LA := LA) external party iraw iwords)

def simulator (A : Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork) :
    Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork :=
  fun k => (E k).simulator sid (enc k) (key k) (A k)

example (A) (C) (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C) (k : ℕ) (z : List Bool) :
  Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k z
  = Quantum.GlobalPort.exec (E k).setup ((E k).real sid (enc k) (key k)) (A k) C (Z k) k z := rfl
example (A) (C) (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C) (k : ℕ) (z : List Bool) :
  Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party) (simulator E sid port external party A) C Z k z
  = Quantum.GlobalPort.exec (E k).setup ((E k).ideal sid) ((E k).simulator sid (enc k) (key k) (A k)) C (Z k) k z := rfl

/-- dependent-type version of actualTests -/
def tests (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) : TestList := fun k =>
  let ctx := Global.AuthenticatedAbsorb.joint (A k) C (Z k)
  keyTests k (E k) sid (ctx k (z k)) (ctx.init k (z k)) C

/-- pointwise reduction through the CSLib `run` -/
theorem run_bound (A) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) (k : ℕ) (hk : 2 ≤ k) (Q : ℕ)
    (hq : OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) Q) :
    |(Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k (z k) true).toReal -
     (Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
        (simulator E sid port external party A) C Z k (z k) true).toReal| ≤
      ((tests E sid port external party A C Z z k).map (charge k)).sum + residual k C Q (cutoff k) := by
  obtain ⟨_,rfl,hs⟩ := gaussian_reduction k (E k) sid hk (A k)
  exact hs C (Z k) k (z k) Q (cutoff k) (positive k) hq
end QromOT.BatchOT.Grouped.Lattice.Certified
