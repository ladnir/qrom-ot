import QromOT.Grouped.Certified.Sample.Codes
import QromOT.Grouped.Simulator

/-! # X2a: exact samplers for the coin draws of the four-way machines

Every random draw of the real machines and of the simulator's initialization is reproduced
exactly, in its word code, by a fair-coin machine clocked polynomially in the security
parameter:

* `receiverCoins_exact : Exact recvCode (fun k => (shape k).receiverCoins (key k))`
* `senderCoins_exact : Exact sendCode (fun k => (shape k).senderCoins (enc k))`
* `simTape_exact : Exact tapeCode (fun k => Sim.Memory.tape <$> Sim.init (enc k) (key k) (shape k))`
* `realCoins_exact : Exact coinsCode realCoins`, where `realCoins k` is the pair of coin tapes
  drawn by `E.real`'s `init` and by the controller's honest branch (`Sample.real_init`,
  `Sample.honest_init` in `Sample/Init.lean`).

`Exact c d` is `IsPPTOn encUnary encBits (fun k => word (c k) <$> d k)`; `Exact.param` turns it
into the `encPPTParam n` form of `DepQPTCertificate.init`.

The draws are uniform over full codes. `samplePi` draws (key and encryption coins, and the
simulator's per-branch keys) have the product law (`samplePi_uniform`), which is uniform since
`key k` and `enc k` are uniform; so the choice-ordered enumeration inside `samplePi` does not
matter.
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
open Cslib.Probability.PMF (uniformOfFintype)

theorem nonempty_branch (k : ℕ) : Nonempty (shape k).A := ⟨(shape k).bits.symm 0⟩
attribute [local instance] nonempty_branch

theorem key_law (k : ℕ) : (key k).eval = uniformOfFintype (Bits (kcSize k)) :=
  ProbComp.eval_uniform (Bits (kcSize k))

theorem enc_law (k : ℕ) : (enc k).eval = uniformOfFintype (Bits (ecSize k)) :=
  ProbComp.eval_uniform (Bits (ecSize k))

/-! ## Receiver coins -/

theorem receiverCoins_exact : Exact recvCode (fun k => (shape k).receiverCoins (key k)) := by
  have h := ((exact_uniform (X := fun k => (shape k).G → (shape k).A)
    (width_pi (width_bits (const 2)) n_ppt) fun k => full_pi (full_bits _) _).prod
    ((exact_samplePi (ι := fun k => (shape k).G) (α := fun k => Bits (kcSize k)) (c := fun k => (bitsCode (kcSize k)).pi (n k))
      (width_pi (width_bits kcSize_ppt) n_ppt) (fun k => full_pi (full_bits _) _) key_law).prod
    ((exact_uniform (X := fun k => (shape k).G → (batch k).Pad)
      (width_pi (width_bits padSize_ppt) n_ppt) fun k => full_pi (full_bits _) _).prod
    ((exact_uniform (X := fun k => (shape k).G → (batch k).Pad)
      (width_pi (width_bits padSize_ppt) n_ppt) fun k => full_pi (full_bits _) _).prod
    (exact_uniform (X := fun k => (batch k).OutSeed)
      (width_grid n_ppt n_ppt) fun k => full_grid _ _))))).transfer recvEquiv
  refine h.congr fun k => congrArg ProbComp.eval ?_
  simp only [receiverCoins, map_bind, bind_assoc, pure_bind, map_pure]
  rfl

/-! ## Sender coins -/

theorem nonempty_head (k : ℕ) : Nonempty (shape k).H := ⟨(0 : ZMod 2)⟩
attribute [local instance] nonempty_head

theorem nonempty_encCoins (k : ℕ) : Nonempty (batch k).EncCoins := ⟨(0 : Bits (ecSize k))⟩
theorem nonempty_keyCoins (k : ℕ) : Nonempty (batch k).KeyCoins := ⟨(0 : Bits (kcSize k))⟩
attribute [local instance] nonempty_encCoins nonempty_keyCoins

/-- Independent draws over pairs, curried. -/
theorem curry_samplePi_uniform {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [Nonempty γ] {S : ProbComp γ}
    (hS : S.eval = uniformOfFintype γ) :
    (Function.curry <$> samplePi (ι := α × β) S).eval = uniformOfFintype (α → β → γ) := by
  rw [ProbComp.eval_map, samplePi_uniform hS]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.curry α β γ)

theorem senderCoins_exact : Exact sendCode (fun k => (shape k).senderCoins (enc k)) := by
  have h := ((exact_uniform (X := fun k => (batch k).Row → (batch k).L)
    (width_pi (width_bits label_ppt) rawRows_ppt) fun k => full_pi (full_bits _) _).prod
    ((exact_uniform (X := fun k => {δ : (batch k).L // (batch k).π δ = 1})
      diff_width diff_full).prod
    ((exact_uniform (X := fun k => (batch k).Salt) (width_bits saltSize_ppt) fun k => full_bits _).prod
    ((exact_uniform (X := fun k => ZMod 2 → (batch k).Offset)
      (width_pi (width_bits (const 0)) (const 2)) fun k => full_pi (full_bits _) _).prod
    ((exact_of_law (X := fun k => (shape k).G → (shape k).H → (batch k).EncCoins)
      (c := fun k => ((bitsCode (ecSize k)).pi 2).pi (n k))
      (width_pi (width_pi (width_bits ecSize_ppt) (const 2)) n_ppt)
      (fun k => full_pi (full_pi (full_bits _) _) _)
      (d := fun k => Function.curry <$> samplePi (ι := (shape k).G × (shape k).H) (enc k))
      fun k => curry_samplePi_uniform (γ := Bits (ecSize k)) (enc_law k)).prod
    ((exact_uniform (X := fun k => (shape k).G → (shape k).A → (shape k).codec.Random)
      (branchGrid_width (width_bits label_ppt)) fun k => branchGrid_full k (full_bits _)).prod
    (exact_uniform (X := fun k => (batch k).OutSalt) (width_bits n_ppt)
      fun k => full_bits _))))))).transfer sendEquiv
  refine h.congr fun k => congrArg ProbComp.eval ?_
  simp only [senderCoins, map_bind, bind_assoc, pure_bind, map_pure, bind_map_left]
  rfl

/-! ## The coin pair of the real machines and of the controller's honest branch -/

/-- The receiver coins, then the sender coins. -/
def realCoins (k : ℕ) : ProbComp ((shape k).Receiver × (shape k).Sender) := do
  let r ← (shape k).receiverCoins (key k)
  let s ← (shape k).senderCoins (enc k)
  pure (r, s)

/-- The receiver code followed by the sender code. -/
def coinsCode (k : ℕ) : BitCode ((shape k).Receiver × (shape k).Sender) :=
  (recvCode k).prod (sendCode k)

theorem coins_full (k : ℕ) : Full (coinsCode k) := full_prod (recv_full k) (send_full k)
theorem coins_width : HasWidth coinsCode := width_prod recv_width send_width

theorem realCoins_exact : Exact coinsCode realCoins :=
  receiverCoins_exact.prod senderCoins_exact

/-! ## The simulator tape -/

theorem nonempty_key (k : ℕ) : Nonempty (batch k).Key := ⟨(0 : Bits (keySize k))⟩
theorem nonempty_pad (k : ℕ) : Nonempty (batch k).Pad := ⟨(0 : Bits (n k * 2))⟩
theorem nonempty_msg (k : ℕ) : Nonempty (batch k).M := ⟨(0 : Bits (n k))⟩
theorem nonempty_data (k : ℕ) : Nonempty (shape k).D := ⟨((fun _ => 0, fun _ => 0) :
  Layout.Pad (Fin (n k)) × Layout.Pad (Fin (n k)))⟩
attribute [local instance] nonempty_key nonempty_pad nonempty_msg nonempty_data

theorem simTape_exact :
    Exact tapeCode (fun k => Sim.Memory.tape <$> Sim.init (enc k) (key k) (shape k)) := by
  have h := (receiverCoins_exact.prod (senderCoins_exact.prod
    ((exact_of_law (X := fun k => (shape k).G → (shape k).A → (batch k).KeyCoins)
      (c := fun k => branchGrid k (bitsCode (kcSize k)))
      (branchGrid_width (width_bits kcSize_ppt)) (fun k => branchGrid_full k (full_bits _))
      (d := fun k => Function.curry <$> samplePi (ι := (shape k).G × (shape k).A) (key k))
      fun k => curry_samplePi_uniform (γ := Bits (kcSize k)) (key_law k)).prod
    ((exact_uniform (X := fun k => (shape k).First) Wire.width_first Wire.full_first).prod
    ((exact_uniform (X := fun k => (shape k).Masks) mask_width mask_full).prod
    ((exact_uniform (X := fun k => BitVec (batch k).wb) bv_width fun k => bv_full _).prod
    ((exact_uniform (X := fun k => (batch k).Check → ZMod 2) (width_bits count_ppt)
      fun k => full_bits _).prod
    ((exact_uniform (X := fun k => Fin (batch k).n → (batch k).M) (width_grid n_ppt n_ppt)
      fun k => full_grid _ _).prod
    (exact_uniform (X := fun k => (batch k).Choice) (width_bits n_ppt)
      fun k => full_bits _))))))))).transfer tapeEquiv
  refine h.congr fun k => congrArg ProbComp.eval ?_
  simp only [Sim.init, map_bind, bind_assoc, pure_bind, map_pure, bind_map_left]
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.Sample
