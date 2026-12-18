import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Branches

/-! # X5m2 (growth): the encoded state grows only by programmed cells

* `growthOf Sid r = 2 * ((8 * W + 6) * |r|)`, `W` the width of the session code: the growth bound
  of an activation with request word `r`; `growthOf_poly`.
* `frames_cost`: the framed words of `v` cost at most `2 * |v|` (`2 * |e| + 1` each).
* `program_growth`: a programming step adds at most `(8 * W + 6) * |r|` bits to the cache word
  (the accepted frames of `dropDelimited r`, each behind the framed session word).
* `preserve_step`: every supported result of a word activation from an encoded state is at most
  `growthOf Sid r` longer than the state word (classical and evaluation activations keep the
  static and cache words and the fixed-width live word).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode originDecode)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word)
open Turing.MultiTapeTM
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited length_delimit
  encList_cons)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

variable (Sid) in
/-- **The growth bound** of an activation with request word `r`. -/
def growthOf (r : List Bool) : ℕ := 2 * ((8 * (Global.Session.wire (Sid := Sid)).width + 6) * r.length)

theorem growthOf_poly :
    PolyBounded (fun pair : PPTParam 0 × List Bool => (encProd (encPPTParam 0) encBits pair).length)
      (fun pair => growthOf Sid pair.2) := by
  refine PolyBounded.of_forall_le (2 * (8 * (Global.Session.wire (Sid := Sid)).width + 6)) 1
    fun pair => ?_
  have h : pair.2.length ≤ (encProd (encPPTParam 0) encBits pair).length := by
    rw [Cslib.Encoding.length_encProd, encBits_apply]
    omega
  rw [pow_one, growthOf, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-! ### Frames -/

theorem frames_cost (v : List Bool) :
    ((frames v).map fun e => 2 * e.length + 1).sum ≤ 2 * v.length := by
  fun_induction frames v with
  | case1 => simp
  | case2 v hv ih =>
    rw [List.map_cons, List.sum_cons]
    have h1 := length_undelimit_add_dropDelimited_le v
    have h2 := length_dropDelimited_lt hv
    omega

theorem new_le (os : List Bool) (q : List Bool → Bool) (l : List (List Bool)) :
    (encList encBits ((l.filter q).map fun e => delimit os ++ e)).length ≤
      (4 * os.length + 3) * (l.map fun e => 2 * e.length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, Nat.mul_add]
    split
    · simp only [List.map_cons, encList_cons, encBits_apply, List.length_append, length_delimit]
      have h1 : 2 * a.length ≤ (4 * os.length + 3) * (2 * a.length) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add (4 * os.length + 3) (2 * a.length) 1, Nat.mul_one]
      omega
    · exact ih.trans (Nat.le_add_left _ _)

theorem originSession_le (c : Caller (Position Sid 2)) :
    (originSession c).length ≤ (Global.Session.wire (Sid := Sid)).width := by
  rcases c with _ | _ | ⟨i, _ | _⟩ <;> simp [originSession, length_word]

/-! ### Programming -/

/-- **A programming step adds at most `(8 * W + 6) * |r|` bits to the cache word.** -/
theorem program_growth (k : ℕ) (r s : List Bool) :
    (encList (cellEnc Sid k) (programOut (Sid := Sid) k r s).2).length ≤
      (encList (cellEnc Sid k) (stateDecode Sid k s).cache).length +
        (8 * (Global.Session.wire (Sid := Sid)).width + 6) * r.length := by
  have e := program_cache (Sid := Sid) k (originDecode Sid (undelimit r)) (dropDelimited r) s
  have hold : cacheNorm Sid k (cachePart s) =
      encList (cellEnc Sid k) (stateDecode Sid k s).cache := (cacheDecode_norm k _).symm
  rw [e, hold]
  split
  · rw [List.length_append]
    have h1 := new_le (originSession (originDecode Sid (undelimit r))) (inCode (setupEntry k))
      (frames (dropDelimited r))
    have h2 := frames_cost (dropDelimited r)
    have h3 := length_dropDelimited_le r
    have h4 := originSession_le (Sid := Sid) (originDecode Sid (undelimit r))
    have h5 : (4 * (originSession (originDecode Sid (undelimit r))).length + 3) *
        ((frames (dropDelimited r)).map fun e => 2 * e.length + 1).sum ≤
          (8 * (Global.Session.wire (Sid := Sid)).width + 6) * r.length :=
      calc _ ≤ (4 * (Global.Session.wire (Sid := Sid)).width + 3) * (2 * r.length) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    omega
  · omega

/-! ### Lengths of the next state -/

theorem toStatic_cache {k : ℕ} (st : HonestState Sid k) (c : CacheList (shape k) Sid) :
    toStatic {st with cache := c} = toStatic st := rfl

theorem length_classical (fake : Bool) {k : ℕ} (st : HonestState Sid k) (i : _) :
    (stateEnc Sid k (st.classical fake i).2).length = (stateEnc Sid k st).length := by
  rw [length_stateEnc, length_stateEnc]
  rfl

theorem length_program (k : ℕ) (r s : List Bool) :
    (stateEnc Sid k {stateDecode Sid k s with cache := (programOut (Sid := Sid) k r s).2}).length ≤
      (stateEnc Sid k (stateDecode Sid k s)).length + growthOf Sid r := by
  have h : (encList (cellEnc Sid k) ({stateDecode Sid k s with
      cache := (programOut (Sid := Sid) k r s).2} : HonestState Sid k).cache).length ≤
      (encList (cellEnc Sid k) (stateDecode Sid k s).cache).length +
        (8 * (Global.Session.wire (Sid := Sid)).width + 6) * r.length :=
    program_growth (Sid := Sid) k r s
  rw [length_stateEnc, length_stateEnc, toStatic_cache, growthOf]
  omega

section Input
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem length_netState (k : ℕ) (t s : List Bool) :
    (stateEnc Sid k (netState (Sid := Sid) fake k t s)).length =
      (stateEnc Sid k (stateDecode Sid k s)).length := by
  rw [length_stateEnc, length_stateEnc]
  rfl

/-- **Every supported result of a word activation stays within the growth bound.** -/
theorem preserve_step (p : PPTParam 0) (req : (honestImports sid external).Channel × List Bool)
    (st0 : HonestState Sid p.secParam) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (step G sid w fake external p req (stateEnc Sid p.secParam st0))) :
    res.2.length ≤ (stateEnc Sid p.secParam st0).length + growthOf Sid req.2 := by
  obtain ⟨ch, r⟩ := req
  have hd : (stateEnc Sid p.secParam (stateDecode Sid p.secParam (stateEnc Sid p.secParam st0))).length
      = (stateEnc Sid p.secParam st0).length := by rw [stateDecode_enc]
  rcases ch with ((u | u) | (_ | _))
  · obtain rfl : u = () := rfl
    rw [step_party] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres
    dsimp only
    rw [length_classical, hd]
    exact Nat.le_add_right _ _
  · obtain rfl : u = () := rfl
    rcases r with _ | ⟨_ | _, t⟩
    · rw [step_routed_control G sid w fake external p [] _ rfl] at hres
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      subst hres
      dsimp only
      rw [hd]
      exact Nat.le_add_right _ _
    · rw [step_routed_control G sid w fake external p (false :: t) _ rfl] at hres
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      subst hres
      dsimp only
      rw [hd]
      exact Nat.le_add_right _ _
    · rw [step_routed_net] at hres
      simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      subst hres
      dsimp only
      rw [length_netState, hd]
      exact Nat.le_add_right _ _
  · rw [step_eval] at hres
    simp only [OracleComp.support, OracleComp.supportWith_map, Set.mem_image] at hres
    obtain ⟨y, -, rfl⟩ := hres
    dsimp only
    rw [hd]
    exact Nat.le_add_right _ _
  · rw [step_program] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    have hl := length_program (Sid := Sid) p.secParam r (stateEnc Sid p.secParam st0)
    rw [hd] at hl
    rw [hres]
    convert hl using 3

end Input

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
