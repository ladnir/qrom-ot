import EchoOT.BatchOT.Global.ReceiverPublicCaller
import EchoOT.BatchOT.Global.ReceiverIdealExchange
import EchoOT.BatchOT.Global.ReceiverFSFaithful

/-! # Coupling the native FS and global initializers at a target SID -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverInitializers
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable FourPort FixedTables ReceiverFSFaithful
open ReceiverSessionLaw

variable {P : Params} {Sid α : Type} [Session Sid] [ds : DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The four port tables in an FS state have the independent single-session law.
Party tapes remain private draws in their original order. -/
theorem real_init (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (k : FS.State P → PMF α) :
    (FS.ReceiverExchange.real encS keyS κ).init.eval.bind k =
      (single P).bind fun T => (recvCoinsS P keyS).eval.bind fun r =>
        (sendCoinsS P encS).eval.bind fun s => k (initialState T r s) := by
  simp only [FS.ReceiverExchange.real, QMachine.routeCorrupt, FS.protocol, RO.init, single,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- Integrate a fixed-table honest run over the actual setup's independent
bank and the sender tape. Equivalently, first fix an auxiliary bank and then
use the genuine local FS initializer at the target, retaining all foreign tables.
This equality also eliminates the irrelevant private tape of the corrupted party. -/
theorem honest_resample {a b : ℕ} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (dummy : RecvCoins P)
    (Z : ProbOracleComp (ReceiverWide.Source P W a b) α) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((independentTables P Sid).eval.bind fun bank => (sendCoinsS P encS).eval.bind fun s =>
      (native L sid bank (initialState (bank sid) dummy s)).run Z ρ) =
      (independentTables P Sid).eval.bind fun base =>
        (FS.ReceiverExchange.real encS keyS κ).init.eval.bind fun st =>
          (native L sid (Function.update base sid (ofState st)) st).run Z ρ := by
  rw [resample sid]
  apply congrArg (PMF.bind _)
  funext base
  erw [real_init encS keyS κ (fun st => (native L sid (Function.update base sid (ofState st)) st).run Z ρ)]
  apply congrArg (PMF.bind _)
  funext T
  simp only [Function.update_self]
  rw [PMF.bind_comm (recvCoinsS P keyS).eval (sendCoinsS P encS).eval]
  apply congrArg (PMF.bind _)
  funext s
  conv_lhs => rw [← PMF.bind_const (recvCoinsS P keyS).eval ((native L sid (Function.update base sid T)
    (initialState T dummy s)).run Z ρ)]
  apply congrArg (PMF.bind _)
  funext r
  exact native_dummy_receiver L sid _ (initialState T dummy s) r Z ρ

open Compact FS.ReceiverExchange

/-- State of the table-backed FS ideal machine before the caller's first
activation. The private controller has no pending packet and the OT has
its normal empty initial state. -/
def idealState (T : Tables P) (m : ReceiverCore.Memory P) :
    Local P × ((ReceiverCore.Memory P × P.Table × P.BindTable) × BatchState P) :=
  (⟨⟨T.first,T.challenge⟩,none⟩, (m,T.main,T.bind), {})

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] in
set_option backward.isDefEq.respectTransparency false in
/-- The FS ideal adapter samples first/challenge independently of both the
table-backed controller and the actual batch OT. Expose all four domains as
one target draw, as in the global setup. -/
theorem ideal_init (encS : ProbComp P.EncCoins) (κ : ℕ)
    (k : Local P × ((ReceiverCore.Memory P × P.Table × P.BindTable) × BatchState P) → PMF α) :
    ((ReceiverIdealExchange.withAdapter (P := P)).comp (idealWorld (ReceiverCore.simRt encS) κ {1})).init.eval.bind k =
      (single P).bind fun T => (ReceiverCore.controller encS).init.eval.bind fun m => k (idealState T m) := by
  have hi : (((idealProtocol P) κ {1}).routeCorrupt {1}).init.eval = PMF.pure ({} : BatchState P) := rfl
  simp only [ReceiverIdealExchange.withAdapter, idealWorld, hi,
    QMachine.liftRight,
    FS.ReceiverExchange.adapter, ReceiverCore.simRt, ReceiverCore.withBackends,
    Parallel.keepRight, Parallel.pair, tableMain, tableBind, single,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  let U := Cslib.Probability.PMF.uniformOfFintype
  erw [PMF.bind_comm (U P.BindTable) (U P.Table)]
  apply congrArg (PMF.bind _)
  funext main
  apply congrArg (PMF.bind _)
  funext bind
  rw [PMF.bind_comm (ReceiverCore.controller encS).init.eval (U (P.Flight1 → BitVec P.wb))]
  apply congrArg (PMF.bind _)
  funext first
  rw [PMF.bind_comm (ReceiverCore.controller encS).init.eval (U (FS.Digests P → P.Seed))]
  rfl

/-- Recover the public target tables and local classical state of the global
simulator from the table-backed FS controller. -/
def unpack (v : Local P × ((ReceiverCore.Memory P × P.Table × P.BindTable) × BatchState P)) :
    Tables P × ReceiverIdeal.Data P :=
  (⟨v.2.1.2.1,v.2.1.2.2,v.1.hashes.first,v.1.hashes.challenge⟩,
    ⟨v.2.1.1,v.1.inbox⟩,v.2.2)

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of native global ideal and table-backed FS initializers against
any joint continuation of the public bank, simulator memory, and ideal OT. -/
theorem ideal_resample (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (k : (Sid → Tables P) → ReceiverIdeal.Data P → PMF α) :
    (ReceiverRuntimeStock.stock sid encS κ).init.eval.bind (fun x => k x.2.tables x.1) =
      (independentTables P Sid).eval.bind fun base =>
        ((ReceiverIdealExchange.withAdapter (P := P)).comp (idealWorld (ReceiverCore.simRt encS) κ {1})).init.eval.bind
          fun v => k (Function.update base sid (unpack v).1) (unpack v).2 := by
  rw [ReceiverRuntimeStock.stock_init_eval]
  simp only [PMF.bind_bind,PMF.bind_map]
  rw [resample sid]
  apply congrArg (PMF.bind _)
  funext base
  erw [ideal_init encS κ (fun v => k (Function.update base sid (unpack v).1) (unpack v).2)]
  rfl

end EchoOT.BatchOT.Global.ReceiverInitializers
