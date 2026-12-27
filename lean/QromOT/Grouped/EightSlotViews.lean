import QromOT.Grouped.EightBanks

/-! # Resampling the hidden check and message entries at their actual disclosures -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
variable (T : S.Book) (U : Tags S) (V : Outputs S) (t : Split.Local S) (d : Odd S)

open QromOT.BatchOTq (zmod2_eq_or zmod2_succ_ne)

def diff := {t with s := {t.s with difference := d.val}}
def eta (n : Salt) := {t with s := {t.s with η := n}}
def zeta (n : Salt) := {t with s := {t.s with ζ := n}}
def noise (w : S.J → Bit) := {t with noise := w}
def pads (p : Fin S.n → Msg) := {t with pads := p}

def reply (r : Bool) : Strategy S :=
  if r then (split (overlay T U V) t).2 else (translated (overlay T U V) (diff t d)).2

def branch (r o : Bool) : Strategy S where
  first := (reply T U V t d r).first
  last := (reply T U V t d o).last

variable (k : S.KeysMsg)

theorem replace_check :
    (reply T (putTag T U t k d) V t d false).first k = (reply T U V t d true).first k := by
  refine Prod.ext rfl ?_
  funext j v
  let w := z T t k j
  change putTag T U t k d (t.s.η,c T t k,j,v,lam S.π (δ T t k d) v w) =
    if v = S.π w then U (t.s.η,c T t k,j,S.π w,w) else t.noise j
  rcases zmod2_eq_or v (S.π w) with rfl|rfl
  · simp only [lam,zmod2_add_self,zero_smul,add_zero,↓reduceIte]
    exact tag_kept T U t k d j
  · have he : S.π w + 1 + S.π w = 1 := by rw [add_comm (S.π w) 1,add_assoc,zmod2_add_self,add_zero]
    simp only [lam,he,one_smul,zmod2_succ_ne,↓reduceIte]
    exact (tagSlice T t k d).at_cell U t.noise j

theorem replace_output (M : S.InputPairs) (u : Correction S.n) :
    (reply T U (putOut T V t k d M u) t d false).last k M u =
      (reply T U V t d true).last k M u := by
  refine Prod.ext rfl ?_
  funext j a
  let w := y T t k u j
  let v := choice T t k u j
  have hv : v + u.2 j = S.π w := by
    change u.2 j + S.π w + u.2 j = _
    rw [add_comm (u.2 j),add_assoc,zmod2_add_self,add_zero]
  change M j a + putOut T V t k d M u
      (t.s.ζ,j,a + u.2 j,lam S.π (δ T t k d) (a + u.2 j) w) =
    if a = v then M j v + V (t.s.ζ,j,S.π w,w) else t.pads j
  rcases zmod2_eq_or a v with rfl|rfl
  · simp only [hv,lam,zmod2_add_self,zero_smul,add_zero,↓reduceIte]
    exact congrArg (_ + ·) (out_kept T V t k d M u j)
  · have hs : v + 1 + u.2 j = S.π w + 1 := by rw [add_assoc,add_comm 1,← add_assoc,hv]
    have he : S.π w + 1 + S.π w = 1 := by rw [add_comm (S.π w) 1,add_assoc,zmod2_add_self,add_zero]
    have hit : putOut T V t k d M u (t.s.ζ,j,S.π w + 1,w + δ T t k d) =
        t.pads j + M j (v+1) := (outSlice T t k d u).at_cell V
          (fun i => t.pads i + M i (choice T t k u i + 1)) j
    simp only [hs,lam,he,one_smul,zmod2_succ_ne,↓reduceIte,hit]
    rw [add_comm (t.pads j),← add_assoc,add_self_eq_zero_of_zmod2,zero_add]

def hideTag (U : Tags S) (n : Salt) : Tags S := fun a => if a.1 = n then 0 else U a
def hideOut (V : Outputs S) (n : Salt) : Outputs S := fun a => if a.1 = n then 0 else V a

theorem hide_tag : hideTag (putTag T U t k d) t.s.η = hideTag U t.s.η := by
  funext a
  unfold hideTag
  split
  · rfl
  · by_contra h
    obtain ⟨i,rfl⟩ := tagChange T U t k d a h
    exact ‹(tagCell T t k d i).1 ≠ t.s.η› rfl

theorem hide_out (M : S.InputPairs) (u : Correction S.n) :
    hideOut (putOut T V t k d M u) t.s.ζ = hideOut V t.s.ζ := by
  funext a
  unfold hideOut
  split
  · rfl
  · by_contra h
    obtain ⟨i,rfl⟩ := outChange T V t k d M u a h
    exact ‹(outCell T t k d u i).1 ≠ t.s.ζ› rfl

def banks (r o : Bool) (a b' : Bool) (x : Log S) : S.Book :=
  let U' := match keyOf x with
    | none => if a then hideTag U t.s.η else U
    | some i => if r then putTag T U t i d else U
  let V' := match x.stage with
    | .finished i M u => if o then putOut T V t i d M u else V
    | _ => if b' then hideOut V t.s.ζ else V
  overlay (visible T t x) U' V'

theorem overlay_visible (x : Log S) :
    overlay (visible T t x) U V = visible (overlay T U V) t x := by
  have aux (i : S.KeysMsg) :
      overlay (Split.install T (response T t i).1.1 t.h) U V =
      Split.install (overlay T U V) (response T t i).1.1 t.h := by
    funext ⟨p,a⟩
    by_cases e : p = .bind
    · subst p
      by_cases h : a = (response T t i).1.1
      · subst a; simp [overlay,Split.install]
      · simp [overlay,Split.install,h]
    · rw [Split.other _ _ _ e]
      cases p <;> first | contradiction | rfl
  rcases x with ⟨_|_|_,_⟩ <;> first | rfl | exact aux _

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
