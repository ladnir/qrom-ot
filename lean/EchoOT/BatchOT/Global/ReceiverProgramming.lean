import EchoOT.BatchOT.Global.ReceiverTableLaw
import EchoOT.BatchOT.Global.ReceiverHybridBridge
import EchoOT.BatchOT.Global.ReceiverSimPacket
import EchoOT.BatchOT.Global.ReceiverLazyWrite

/-! # Programming the receiver's salted packet digest

The trigger input is the receiver's first effective key message. The two
experiments release the FS packet and tags after the trusted one-use request.
The honest-packet hybrid reads the existing digest; the programmed hybrid
uses a private uniform digest. Repeating a request returns no packet.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverProgramming
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable FourPort FixedTables ReceiverHybridBridge

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid]
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- Common private draws for the two experiments. The independent shadow
and digest samples can be ignored by the endpoint that does not use them. -/
structure Draw (P : Params) (Sid : Type) where
  bank : Sid → Tables P
  coins : SendCoins P
  auxiliary : P.BindTable
  h : BitVec P.wb

def sample [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed]
    (coins : ProbComp (SendCoins P)) : ProbComp (Draw P Sid) := do
  let c ← coins
  let bank ← independentTables P Sid
  let aux ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  return ⟨bank,c,aux,h⟩

def pkt (t : Tables P) (c : SendCoins P) (n : P.Salt) (k : P.Flight1) : P.Packet :=
  Sender.packet t.main {c with η := n} k

def source (prog : Bool) (sid : Sid) (d : Draw P Sid) (n : P.Salt) (k : P.Flight1) :
    ReceiverWrite.RequestWrite P :=
  let p := pkt (d.bank sid) d.coins n k
  (p, if prog then d.h else (d.bank sid).bind p)

omit [DecidableEq Sid] in
/-- The source mode and digest coin cannot change the packet address. -/
theorem source_packet (prog : Bool) (sid : Sid) (d : Draw P Sid) (n : P.Salt) (k : P.Flight1) :
    (source prog sid d n k).1 = pkt (d.bank sid) d.coins n k := rfl

omit [DecidableEq Sid] in
theorem pkt_salt (t : Tables P) (c : SendCoins P) (n : P.Salt) (k : P.Flight1) :
    (pkt t c n k).1 = n := rfl

/-- Only the accepted request releases an FS response. The digest drives the
FS challenge and is checked against the released packet through the public bank. -/
def release (prog : Bool) (sid : Sid) (d : Draw P Sid) (n : P.Salt) (k : P.Flight1)
    (ok : Bool) : Option (P.Flight4 × P.L) :=
  if ok then
    let t := d.bank sid
    let req := source prog sid d n k
    let seed := t.challenge (t.first k,req.2)
    some ((req.1, Sender.tags t.main {d.coins with η := n} seed), Sender.delta t.main {d.coins with η := n} seed)
  else none

omit [DecidableEq Sid] in
theorem real_response (sid : Sid) (d : Draw P Sid) (st : FS.State P)
    (ht : d.bank sid = ofState st) (hc : d.coins = st.s) (k : P.Flight1) :
    release false sid d st.s.η k true = some (FS.respond st.T st.H st.bind st.s k) := by
  simp [release,source,pkt,ht,hc,ofState,FS.respond,FS.seed]

abbrev Environment (P : Params) (a b : ℕ) :=
  PublicEnvironment P P.Flight1 (Option (P.Flight4 × P.L)) a b

variable [Fintype Sid] [Nonempty P.Salt] [Nonempty P.Table] [Nonempty P.Seed]

def experiment (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  stockMixture L sid (sample coins) Draw.bank (source prog sid) (release prog sid) Z κ z

def shadowExperiment (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  (ReceiverShadow.machine L sid (ReceiverShadow.initial (sample coins) fun x n =>
    ReceiverShadow.shadow L sid {tables := x.bank} {} x.auxiliary
      (fun salt => fire sid (source prog sid x salt) (release prog sid x salt)) n)).run
    (Z κ z) (Z.init κ z)

theorem shadow_hop (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded
      (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1))) (Z κ z) Q) (E : Set Bool) :
    |((shadowExperiment prog L sid coins Z κ z).toOuterMeasure E).toReal -
      ((experiment prog L sid coins Z κ z).toOuterMeasure E).toReal| ≤
        2 * Q / √(Fintype.card P.Salt) :=
  shadow_stock_distance L sid (sample coins) Draw.bank Draw.auxiliary
    (source prog sid) (release prog sid) Z κ z hQ E


/-- A conditioned shadow run, with distinct pre-trigger and underlying banks.
All device instructions and the environment's subsequent calls use the
same scheduler after the trigger. -/
def conditioned (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (T pre : Sid → Tables P) (c : SendCoins P) (n : P.Salt) (h : BitVec P.wb)
    (Z : Environment P a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  let d : Draw P Sid := ⟨T,c,(T sid).bind,h⟩
  let init : ReceiverShadow.RunState P Sid P.Flight1 (Option (P.Flight4 × P.L)) a b :=
    ⟨{}, {tables := T}, some (answer L {tables := pre}),
      fire sid (source prog sid d n) (release prog sid d n)⟩
  (ReceiverShadow.machine L sid (pure init)).run (Z κ z) (Z.init κ z)

omit [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed] in
theorem shadow_draw_eq (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (D : ProbComp (Draw P Sid)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    (ReceiverShadow.machine L sid (ReceiverShadow.initial D fun d n =>
      ReceiverShadow.shadow L sid {tables := d.bank} {} d.auxiliary
        (fun salt => fire sid (source prog sid d salt) (release prog sid d salt)) n)).run
        (Z κ z) (Z.init κ z) =
      D.eval.bind fun d => (𝒰 P.Salt).bind fun n =>
        conditioned prog L sid d.bank (ReceiverHybridSource.shadowSplice d.bank sid n d.auxiliary)
          d.coins n d.h Z κ z := by
  rw [QMachine.run_eq_bind]
  simp only [ReceiverShadow.machine, ReceiverShadow.initial, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  apply congrArg (PMF.bind D.eval)
  funext d
  apply congrArg (PMF.bind (𝒰 P.Salt))
  funext n
  unfold conditioned
  rw [QMachine.run_of_init_pure _ _ _ _ rfl]
  rfl

theorem shadow_as_conditioned (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    shadowExperiment prog L sid coins Z κ z =
      coins.eval.bind fun c => (independentTables P Sid).eval.bind fun T =>
      (𝒰 P.BindTable).bind fun U => (𝒰 (BitVec P.wb)).bind fun h =>
      (𝒰 P.Salt).bind fun n =>
        conditioned prog L sid T (ReceiverHybridSource.shadowSplice T sid n U) c n h Z κ z := by
  rw [shadowExperiment, shadow_draw_eq]
  simp only [sample,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]

/-- Expose the common pre-query bank before the hidden slice and programmed
digest are drawn. Queries over other SIDs keep their original joint law. -/
theorem shadow_prefix_law (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    shadowExperiment prog L sid coins Z κ z =
      coins.eval.bind fun c => (𝒰 P.Salt).bind fun n =>
      (independentTables P Sid).eval.bind fun pre =>
      (𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
        conditioned prog L sid (ReceiverHybridSource.shadowSplice pre sid n G) pre c n h Z κ z := by
  rw [shadow_as_conditioned]
  apply congrArg (PMF.bind _)
  funext c
  calc
    _ = (𝒰 P.Salt).bind (fun n => (independentTables P Sid).eval.bind fun T =>
      (𝒰 P.BindTable).bind fun U => (𝒰 (BitVec P.wb)).bind fun h =>
        conditioned prog L sid T (ReceiverHybridSource.shadowSplice T sid n U) c n h Z κ z) := by
          simp only [PMF.bind_comm (𝒰 P.Salt)]
    _ = _ := by
      apply congrArg (PMF.bind _)
      funext n
      exact ReceiverTableLaw.swap_hidden sid n (fun post pre =>
        (𝒰 (BitVec P.wb)).bind fun h => conditioned prog L sid post pre c n h Z κ z)

private abbrev HybridState (P : Params) (Sid : Type) (a b : ℕ) :=
  ReceiverShadow.RunState P Sid P.Flight1 (Option (P.Flight4 × P.L)) a b

private def prefixState (L : Layout P Sid a b) (pre : Sid → Tables P) : HybridState P Sid a b :=
  ⟨{}, {tables := pre}, some (answer L {tables := pre}), fun _ g => (none,g)⟩

private def reveal (t : Tables P) (c : SendCoins P) (k : P.Flight1) (p : P.Packet) (h : BitVec P.wb) :
    Option (P.Flight4 × P.L) := some ((p, Sender.tags t.main c (t.challenge (t.first k,h))), Sender.delta t.main c (t.challenge (t.first k,h)))

omit [DecidableEq Sid] [Fintype Sid] [Nonempty P.Salt] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem run_pure_shadow (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (HybridState P Sid a b)) (s : HybridState P Sid a b)
    (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    (ReceiverShadow.machine L sid (pure s)).run (Z κ z) (Z.init κ z) =
      (OracleComp.runWith (ReceiverLazyWrite.rawOracle L sid init) (Z κ z)
        (s,zeroExtend (Z.init κ z) (Wires.card ReceiverShadow.Reg))).map Prod.fst := by
  erw [QMachine.run_eq_closedCall, show (ReceiverShadow.machine L sid (pure s)).init = pure s from rfl,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

omit [Fintype Sid] [Nonempty P.Salt] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem conditioned_hidden_data (prog : Bool) (sid : Sid) (pre : Sid → Tables P)
    (c : SendCoins P) (n : P.Salt) (G : P.BindTable) (h : BitVec P.wb) (k : P.Flight1) :
    let T := ReceiverHybridSource.shadowSplice pre sid n G
    let d : Draw P Sid := ⟨T,c,(T sid).bind,h⟩
    source prog sid d n k = (pkt (pre sid) c n k, if prog then h else G (pkt (pre sid) c n k)) ∧
    ∀ ok, release prog sid d n k ok =
      if ok then reveal (pre sid) {c with η := n} k (pkt (pre sid) c n k)
        (if prog then h else G (pkt (pre sid) c n k)) else none := by
  dsimp only
  have htable : ReceiverHybridSource.shadowSplice pre sid n G sid =
      { pre sid with bind := (Receiver.Bind.saltSlice P n).piecewise G (pre sid).bind } := by
    simp [ReceiverHybridSource.shadowSplice]
  have hp : pkt (ReceiverHybridSource.shadowSplice pre sid n G sid) c n k = pkt (pre sid) c n k := by
    simp [pkt,htable]
  have hd : (ReceiverHybridSource.shadowSplice pre sid n G sid).bind (pkt (pre sid) c n k) =
      G (pkt (pre sid) c n k) :=
    ReceiverHybridSource.shadowSplice_at pre sid n G _ (pkt_salt _ _ _ _)
  let T := ReceiverHybridSource.shadowSplice pre sid n G
  let d : Draw P Sid := ⟨T,c,(T sid).bind,h⟩
  have hs : source prog sid d n k = (pkt (pre sid) c n k, if prog then h else G (pkt (pre sid) c n k)) := by
    simp only [source,d,T,hp,hd]
  refine ⟨hs, ?_⟩
  intro ok
  cases ok
  · rfl
  · change release prog sid d n k true = _
    simp only [release, ite_true]
    rw [hs]
    simp [d,T,htable,reveal]

omit [Fintype Sid] [Nonempty P.Salt] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem conditioned_hidden_raw (prog : Bool) (L : Layout P Sid a b) (sid : Sid)
    (pre : Sid → Tables P) (c : SendCoins P) (n : P.Salt) (G : P.BindTable) (h : BitVec P.wb)
    (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    conditioned prog L sid (ReceiverHybridSource.shadowSplice pre sid n G) pre c n h Z κ z =
      (OracleComp.runWith (ReceiverLazyWrite.rawOracle L sid (pure (prefixState L pre))) (Z κ z)
        (Prod.map (ReceiverLazyWrite.hide (ReceiverLazyWrite.shadowBank sid {c with η := n} G)
          (ReceiverLazyWrite.receiverFireBy sid (fun _ => pkt (pre sid) c n) (reveal (pre sid) {c with η := n})
            none (if prog then fun _ => h else G))) id
          (prefixState L pre,zeroExtend (Z.init κ z) (Wires.card ReceiverShadow.Reg)))).map Prod.fst := by
  let T := ReceiverHybridSource.shadowSplice pre sid n G
  let d : Draw P Sid := ⟨T,c,(T sid).bind,h⟩
  have hf : fire sid (source prog sid d n) (release prog sid d n) =
      ReceiverLazyWrite.receiverFireBy sid (fun _ => pkt (pre sid) c n) (reveal (pre sid) {c with η := n})
        none (if prog then fun _ => h else G) := by
    funext k g
    obtain ⟨hs,hr⟩ := conditioned_hidden_data prog sid pre c n G h k
    change source prog sid d n k = _ at hs
    change ∀ ok, release prog sid d n k ok = _ at hr
    unfold fire ReceiverLazyWrite.receiverFireBy
    rw [hs]
    dsimp only
    rw [hr]
    cases prog <;> rfl
  unfold conditioned
  rw [run_pure_shadow L sid (pure (prefixState L pre))]
  simp only [d,T] at hf
  rw [hf]
  rfl

omit [Fintype Sid] [Nonempty P.Salt] [Nonempty P.Table] [Nonempty P.Seed] in
/-- The middle step holds even when the environment depends on the fixed
pre-query bank, salt and coins, provided the hidden draws remain independent. -/
theorem conditioned_middle_exact (L : Layout P Sid a b) (sid : Sid)
    (pre : Sid → Tables P) (c : SendCoins P) (n : P.Salt) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    ((𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
      conditioned false L sid (ReceiverHybridSource.shadowSplice pre sid n G) pre c n h Z κ z) =
    ((𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
      conditioned true L sid (ReceiverHybridSource.shadowSplice pre sid n G) pre c n h Z κ z) := by
  simp only [conditioned_hidden_raw, Bool.false_eq_true, ite_false, ite_true, PMF.bind_const]
  have middle := ReceiverLazyWrite.adaptive_middle_fixed_packet L sid (pure (prefixState L pre)) {c with η := n}
    (pkt (pre sid) c n) (pkt_salt (pre sid) c n) (reveal (pre sid) {c with η := n}) none
    (prefixState L pre,zeroExtend (Z.init κ z) (Wires.card ReceiverShadow.Reg)) (Z κ z)
  exact middle.trans (uniform_prod_bind _)

/-- The exact middle step, after exposing the common pre-query bank. It
includes environments that never trigger, or that choose the key after
arbitrary earlier public queries and measurements. -/
theorem shadow_middle_exact (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    shadowExperiment false L sid coins Z κ z = shadowExperiment true L sid coins Z κ z := by
  rw [shadow_prefix_law false,shadow_prefix_law true]
  exact congrArg (PMF.bind coins.eval) (funext fun c => congrArg (PMF.bind (𝒰 P.Salt))
    (funext fun n => congrArg (PMF.bind (independentTables P Sid).eval)
      (funext fun pre => conditioned_middle_exact L sid pre c n Z κ z)))

/-- Reading the existing digest versus programming a uniform digest in the
stock global-execution mixtures costs at most `4 Q / √|Salt|`. The budget
counts coherent public queries only, on every adaptive path. -/
theorem read_program_distance (L : Layout P Sid a b) (sid : Sid)
    (coins : ProbComp (SendCoins P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded
      (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1))) (Z κ z) Q) (E : Set Bool) :
    |((experiment false L sid coins Z κ z).toOuterMeasure E).toReal -
      ((experiment true L sid coins Z κ z).toOuterMeasure E).toReal| ≤
        4 * Q / √(Fintype.card P.Salt) := by
  have h₀ := shadow_hop false L sid coins Z κ z hQ E
  have h₁ := shadow_hop true L sid coins Z κ z hQ E
  rw [shadow_middle_exact L sid coins Z κ z, abs_sub_comm] at h₀
  have hc : (4 : ℝ) * Q / √(Fintype.card P.Salt) =
      2 * Q / √(Fintype.card P.Salt) + 2 * Q / √(Fintype.card P.Salt) := by ring
  rw [hc]
  exact (abs_sub_le _ _ _).trans (add_le_add h₀ h₁)

end EchoOT.BatchOT.Global.ReceiverProgramming
