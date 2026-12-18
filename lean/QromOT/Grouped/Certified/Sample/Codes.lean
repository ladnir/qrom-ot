import QromOT.Grouped.Certified.Sample.Exact
import QromOT.Grouped.Certified.Codes.Answer
import QromOT.Grouped.Certified.Sizes

/-! # X2a: full word codes for the coin tapes of the four-way machines

Every coin field is a fixed-width block in which every bit pattern is a code (`Full`), so a
uniform draw is one fair coin per bit. Fields are written side by side in declaration order
(`BitCode.prod`), functions out of a group index as consecutive blocks (`BitCode.pi`),
functions out of a branch `Digit` as four blocks (`Wire.branches`).

* `recvCode k : BitCode (shape k).Receiver`: choice digits, key coins, the two address pads,
  the output-map seed.
* `sendCode k : BitCode (shape k).Sender`: base labels, the label difference, salt, offsets,
  encryption coins, pad-oracle seeds, final salt. The difference `δ` has `π δ = δ 0 = 1`; its
  code `diffCode k` omits coordinate `0` (`tail k` bits), and `word_diff` recovers the label word
  by prefixing `true`.
* `tapeCode k : BitCode (Sim.Tape (shape k))`: the simulator tape.

Widths are unary polynomial time (`*_width`) and every code is full (`*_full`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Sample

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open CertifiedPartyUniform (HasWidth width_pi width_prod)
open Wire (Full full_prod full_pi full_bits full_grid full_transfer full_branches width_bits
  width_grid width_branches)

variable (k : ℕ)

/-! ## Component codes -/

/-- One label difference `δ` with `δ 0 = 1`, as its remaining `tail k` coordinates. -/
def diffEquiv : {δ : (batch k).L // (batch k).π δ = 1} ≃ Bits (tail k) where
  toFun δ i := δ.1 (Fin.succ i : Fin (tail k + 1))
  invFun v := ⟨(Fin.cons 1 v : Fin (tail k + 1) → ZMod 2),
    Fin.cons_zero (α := fun _ : Fin (tail k + 1) => ZMod 2) 1 v⟩
  left_inv δ := by
    obtain ⟨d, hd⟩ := δ
    apply Subtype.ext
    have h0 : d (0 : Fin (tail k + 1)) = 1 := hd
    change (Fin.cons 1 (fun i : Fin (tail k) => d i.succ) : Fin (tail k + 1) → ZMod 2) = d
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Fin.cons_zero (α := fun _ : Fin (tail k + 1) => ZMod 2) _ _).trans h0.symm
    · exact Fin.cons_succ (α := fun _ : Fin (tail k + 1) => ZMod 2) _ _ j
  right_inv v := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (tail k + 1) => ZMod 2) 1 v i

/-- The label difference. -/
def diffCode : BitCode {δ : (batch k).L // (batch k).π δ = 1} :=
  (bitsCode (tail k)).transfer (diffEquiv k)

/-- Tuples indexed by groups and branches. -/
abbrev branchGrid {X : Type} (c : BitCode X) : BitCode ((shape k).G → (shape k).A → X) :=
  (Wire.branches c).pi (n k)

/-! ## Receiver coins -/

abbrev RecvTuple := ((shape k).G → (shape k).A) × ((shape k).G → (batch k).KeyCoins) ×
  ((shape k).G → (batch k).Pad) × ((shape k).G → (batch k).Pad) × (batch k).OutSeed

def recvTuple : BitCode (RecvTuple k) :=
  ((bitsCode 2).pi (n k)).prod (((bitsCode (kcSize k)).pi (n k)).prod
    (((bitsCode (n k * 2)).pi (n k)).prod (((bitsCode (n k * 2)).pi (n k)).prod
      (gridCode (n k) (n k)))))

def recvEquiv : (shape k).Receiver ≃ RecvTuple k where
  toFun r := (r.choice, r.key, r.z, r.l, r.matrix)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The receiver coin code.** -/
def recvCode : BitCode (shape k).Receiver := (recvTuple k).transfer (recvEquiv k)

/-! ## Sender coins -/

abbrev SendTuple := ((batch k).Row → (batch k).L) × {δ : (batch k).L // (batch k).π δ = 1} ×
  (batch k).Salt × (ZMod 2 → (batch k).Offset) × ((shape k).G → (shape k).H → (batch k).EncCoins) ×
  ((shape k).G → (shape k).A → (shape k).codec.Random) × (batch k).OutSalt

def sendTuple : BitCode (SendTuple k) :=
  ((bitsCode (label k)).pi (rawRows k)).prod ((diffCode k).prod ((bitsCode (2 * k)).prod
    (((bitsCode 0).pi 2).prod ((((bitsCode (ecSize k)).pi 2).pi (n k)).prod
      ((branchGrid k (bitsCode (label k))).prod (bitsCode (n k)))))))

def sendEquiv : (shape k).Sender ≃ SendTuple k where
  toFun s := (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The sender coin code.** -/
def sendCode : BitCode (shape k).Sender := (sendTuple k).transfer (sendEquiv k)

/-! ## Simulator tape -/

abbrev TapeTuple := (shape k).Receiver × (shape k).Sender ×
  ((shape k).G → (shape k).A → (batch k).KeyCoins) × (shape k).First × (shape k).Masks ×
  BitVec (batch k).wb × ((batch k).Check → ZMod 2) × (Fin (batch k).n → (batch k).M) ×
  (batch k).Choice

/-- The masks, curried by group then branch. -/
def maskCode : BitCode (shape k).Masks :=
  (branchGrid k (bitsCode (n k * 2))).transfer (Equiv.curry _ _ _)

def tapeTuple : BitCode (TapeTuple k) :=
  (recvCode k).prod ((sendCode k).prod ((branchGrid k (bitsCode (kcSize k))).prod
    ((Wire.first k).prod ((maskCode k).prod ((bvCode (digestSize k)).prod
      ((bitsCode (count k)).prod ((gridCode (n k) (n k)).prod (bitsCode (n k)))))))))

def tapeEquiv : Sim.Tape (shape k) ≃ TapeTuple k where
  toFun t := (t.r, t.s, t.keys, t.k, t.z, t.h, t.tags, t.pads, t.correction)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The simulator tape code.** -/
def tapeCode : BitCode (Sim.Tape (shape k)) := (tapeTuple k).transfer (tapeEquiv k)

/-! ## Fullness -/

theorem diff_full : Full (diffCode k) := full_transfer _ (full_bits _)

theorem branchGrid_full {X : Type} {c : BitCode X} (h : Full c) : Full (branchGrid k c) :=
  full_pi (full_branches h) _

theorem bv_full (m : ℕ) : Full (bvCode m) := bvCode_full m

theorem recv_full : Full (recvCode k) :=
  full_transfer _ (full_prod (full_pi (full_bits _) _) (full_prod (full_pi (full_bits _) _)
    (full_prod (full_pi (full_bits _) _) (full_prod (full_pi (full_bits _) _) (full_grid _ _)))))

theorem send_full : Full (sendCode k) :=
  full_transfer _ (full_prod (full_pi (full_bits _) _) (full_prod (diff_full k)
    (full_prod (full_bits _) (full_prod (full_pi (full_bits _) _)
      (full_prod (full_pi (full_pi (full_bits _) _) _)
        (full_prod (branchGrid_full k (full_bits _)) (full_bits _)))))))

theorem mask_full : Full (maskCode k) := full_transfer _ (branchGrid_full k (full_bits _))

theorem tape_full : Full (tapeCode k) :=
  full_transfer _ (full_prod (recv_full k) (full_prod (send_full k)
    (full_prod (branchGrid_full k (full_bits _)) (full_prod (Wire.full_first k)
      (full_prod (mask_full k) (full_prod (bv_full _) (full_prod (full_bits _)
        (full_prod (full_grid _ _) (full_bits _)))))))))

/-! ## Widths -/

theorem diff_width : HasWidth diffCode := width_bits tail_ppt

theorem branchGrid_width {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (h : HasWidth c) :
    HasWidth (fun k => branchGrid k (c k)) := width_pi (width_branches h) n_ppt

theorem bv_width : HasWidth (fun k => bvCode (digestSize k)) := digestSize_ppt

theorem recv_width : HasWidth recvCode :=
  width_prod (width_pi (width_bits (const 2)) n_ppt) (width_prod
    (width_pi (width_bits kcSize_ppt) n_ppt) (width_prod (width_pi (width_bits padSize_ppt) n_ppt)
      (width_prod (width_pi (width_bits padSize_ppt) n_ppt) (width_grid n_ppt n_ppt))))

theorem send_width : HasWidth sendCode :=
  width_prod (width_pi (width_bits label_ppt) rawRows_ppt) (width_prod diff_width
    (width_prod (width_bits saltSize_ppt) (width_prod (width_pi (width_bits (const 0)) (const 2))
      (width_prod (width_pi (width_pi (width_bits ecSize_ppt) (const 2)) n_ppt)
        (width_prod (branchGrid_width (width_bits label_ppt)) (width_bits n_ppt))))))

theorem mask_width : HasWidth maskCode := branchGrid_width (width_bits padSize_ppt)

theorem tape_width : HasWidth tapeCode :=
  width_prod recv_width (width_prod send_width (width_prod (branchGrid_width (width_bits kcSize_ppt))
    (width_prod Wire.width_first (width_prod mask_width (width_prod bv_width
      (width_prod (width_bits count_ppt) (width_prod (width_grid n_ppt n_ppt) (width_bits n_ppt))))))))

/-! ## Word layout -/

/-- The label word of a difference is `true` followed by its code word. -/
theorem word_diff (δ : {δ : (batch k).L // (batch k).π δ = 1}) :
    word (bitsCode (label k)) δ.1 = true :: word (diffCode k) δ := by
  have h0 : δ.1 (0 : Fin (tail k + 1)) = 1 := δ.2
  change List.ofFn ((bitsCode (tail k + 1)).enc δ.1) =
    true :: List.ofFn ((bitsCode (tail k)).enc (diffEquiv k δ))
  rw [FS.Asym.Narrow.BinaryWords.code_bits, FS.Asym.Narrow.BinaryWords.code_bits, List.ofFn_succ,
    h0]
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.Sample
