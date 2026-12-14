import QromOT.Efficiency.Network.Codecs
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPorts
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalExecution

/-! # Word ports for the authenticated real network -/

noncomputable section

namespace QromOT.BatchOT.Global.CertifiedNetworkPorts

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs ReceiverRuntime

/-- The native word format uses the bit order of the structural port codec. -/
def word {X : Type} (c : BitCode X) : X ↪ List Bool where
  toFun x := List.ofFn (c.enc x)
  inj' _ _ h := c.enc.injective (List.ofFn_injective h)

/-- Noncanonical words are sent to a designated well-typed default. -/
def readWord {X : Type} (c : BitCode X) (fallback : X) (w : List Bool) : X :=
  if h : w.length = c.width then
    (c.dec (fun i => w[Fin.cast h.symm i])).getD fallback
  else fallback

theorem readWord_word {X : Type} (c : BitCode X) (fallback x : X) :
    readWord c fallback (word c x) = x := by
  have hw : (word c x).length = c.width := List.length_ofFn
  have hr : (fun i : Fin c.width => (word c x)[Fin.cast hw.symm i]) = c.enc x := by
    funext i
    change (List.ofFn (c.enc x))[i.val] = c.enc x i
    simp
  simp only [readWord, hw, ↓reduceDIte, hr, c.dec_enc, Option.getD_some]

private theorem readWord_of_ne {X : Type} (c : BitCode X) (fallback : X) (w : List Bool)
    (h : ∀ x, word c x ≠ w) : readWord c fallback w = fallback := by
  unfold readWord
  split
  next hw =>
    generalize he : c.dec (fun i => w[Fin.cast hw.symm i]) = a
    cases a with
    | none => rfl
    | some x =>
      exfalso
      apply h x
      change List.ofFn (c.enc x) = w
      rw [c.enc_dec _ _ he]
      apply List.ext_getElem
      · simpa using hw.symm
      · intro i hi hj
        simp
  next => rfl

private def lookup {X : Type} (c : BitCode X) (fallback : X) :
    List X → List Bool → X
  | [], _ => fallback
  | x :: xs, w => if word c x = w then x else lookup c fallback xs w

private theorem lookup_of_mem {X : Type} (c : BitCode X) (fallback : X) (l : List X) {x : X}
    (hx : x ∈ l) : lookup c fallback l (word c x) = x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst y
      simp [lookup]
    · by_cases hxy : y = x
      · subst y
        simp [lookup]
      · have hn : word c y ≠ word c x := fun e => hxy ((word c).injective e)
        simp [lookup, hn, ih h]

private theorem lookup_of_ne {X : Type} (c : BitCode X) (fallback : X) (l : List X) (w : List Bool)
    (h : ∀ x, word c x ≠ w) : lookup c fallback l w = fallback := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [lookup, h, ih]

private theorem lookup_ppt {X : Type} (c : BitCode X) (fallback : X) (l : List X) :
    ComputableInPolyTime (lookup c fallback l) encBits (word c) := by
  induction l with
  | nil => exact ComputableInPolyTime.const fallback
  | cons x xs ih =>
    have he := ComputableInPolyTime.decide_eq'
      (encB := encBits) (encA := encBits)
      (ComputableInPolyTime.const (word c x)) (ComputableInPolyTime.id' (encIn := encBits))
    simpa only [lookup, decide_eq_true_eq] using he.ite (ComputableInPolyTime.const x) ih

/-- Per-parameter computability only. The definition of the decoder is the
structural bit parser, and this finite proof supplies no uniform clock. -/
def decoder {X : Type} (c : BitCode X) (fallback : X) : Decoder (word c) where
  decode := readWord c fallback
  decode_enc := readWord_word c fallback
  computable := by
    classical
    let _ : Finite X := Finite.of_injective c.enc c.enc.injective
    let _ := Fintype.ofFinite X
    let l := (Finset.univ : Finset X).toList
    refine ((lookup_ppt c fallback l).of_enc_eq ?_).exists_degree
    intro w
    by_cases hw : ∃ x, word c x = w
    · obtain ⟨x,rfl⟩ := hw
      rw [lookup_of_mem _ _ _ (by simp [l]), readWord_word]
    · have h x : word c x ≠ w := fun e => hw ⟨x,e⟩
      rw [lookup_of_ne _ _ _ _ h, readWord_of_ne _ _ _ h]

def port {Q R : Type} (q : BitCode Q) (r : BitCode R) (q0 : Q) (r0 : R) : WordPort Q R where
  query := word q
  queryDecoder := decoder q q0
  reply := word r
  replyDecoder := decoder r r0

variable (F : ℕ → Params) (D : ∀ k, Fields (F k))

def realNetwork : Network where
  query k := Schedule (F k)
  reply k := Option (FS.Message (F k))
  lend _ _ _ := Empty

def partyWords : DepWordInterface (fun k => partySpec 2 (BatchInput (F k)) (OTOutput (F k).Output)) :=
  DepWordInterface.net (fun k => port (partyRequest (F k) (D k)) (partyReply (F k) (D k))
    (0,.query) none)

def boundary {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (A : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k))) : Boundary 2 where
  input k := BatchInput (F k)
  output k := OTOutput (F k).Output
  query := AQ
  reply := AR
  partyLend _ _ _ := Empty
  controlLend := LA
  party := ⟨partyWords F D, fun _ _ => 0, fun _ _ => Equiv.equivOfIsEmpty _ _⟩
  control := A

def realPort : RawPort (realNetwork F) :=
  ⟨DepWordInterface.net (fun k => port (schedule (F k) (D k)) (realReply (F k) (D k))
    (.read 0) none), fun _ _ => 0, fun _ _ => (show Empty ≃ Fin 0 from Equiv.equivOfIsEmpty _ _)⟩


def partyPort (k : ℕ) : WordPort (Fin 2 × BatchInput (F k)) (Option (OTOutput (F k).Output)) :=
  port (partyRequest (F k) (D k)) (partyReply (F k) (D k)) (0,.query) none

def realWordPort (k : ℕ) : WordPort (Schedule (F k)) (Option (FS.Message (F k))) :=
  port (schedule (F k) (D k)) (realReply (F k) (D k)) (.read 0) none

/-- The adversary routes both network traffic and corrupted-party inputs.
The external control presentation remains the caller's choice. -/
def realRouted {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (A : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k))) :
    RoutedPort (boundary F D A) (realNetwork F) :=
  RoutedPort.withLending (boundary F D A) (realPort F D)
    (DepWordInterface.net (fun k => (partyPort F D k).sum (realWordPort F D k)))
end QromOT.BatchOT.Global.CertifiedNetworkPorts
