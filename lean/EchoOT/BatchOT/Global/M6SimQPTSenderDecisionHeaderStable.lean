import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionReads

/-! The second batch preserves the first batch's three distinct oracle cells. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Probability
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6HonestQPTSparse
open M6SimQPT (readTape)

variable {P : Params}

theorem senderReadTape_congr {ι : Type} {O : ι → Type}
    (d : P.Table) (read : (x : P.Addr) → ProbOracleComp O (P.Val x)) (xs : List P.Addr) (t : List (Entry P))
    {Y : Type} {f g : List (Entry P) → ProbOracleComp O Y}
    (h : ∀ u, (∀ x, x ∉ xs → table d u x = table d t x) → f u = g u) :
    (readTape read xs t >>= f) = (readTape read xs t >>= g) := by
  induction xs generalizing t with
  | nil => simpa only [readTape,pure_bind] using h t (fun _ _ => rfl)
  | cons a as ih =>
    simp only [readTape,bind_assoc]
    apply congrArg (Bind.bind (read a))
    funext v
    apply ih
    intro u hu
    apply h u
    intro x hx
    have hx' : x ∉ as := fun hm => hx (List.mem_cons_of_mem _ hm)
    have hn : x ≠ a := fun eq => hx (eq ▸ List.mem_cons_self)
    exact (hu x hx').trans (Function.update_of_ne hn _ _)

theorem decisionTags_domain (V : View P) (ρ : P.Seed) (ks : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) {a : P.Addr}
    (ha : a ∈ readOrder (decisionTags V ρ ks f b)) : a.1 = .bit := by
  have h := (readOrder_perm (decisionTags V ρ ks f b)).mem_iff.mp ha
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp h)
  cases i <;> rfl

theorem decisionView_header {d : P.Table} {t u : List (Entry P)}
    (η : P.Salt) (ρ : P.Seed)
    (h : ∀ a : P.Addr, a.1 ≠ .bit → table d u a = table d t a) :
    ((table d u).viewAt η ρ).shared = ((table d t).viewAt η ρ).shared ∧
      ((table d u).viewAt η ρ).checkVal = ((table d t).viewAt η ρ).checkVal ∧
      ((table d u).viewAt η ρ).tweakVal = ((table d t).viewAt η ρ).tweakVal :=
  ⟨h ⟨.setupShared,()⟩ (show Dom.setupShared ≠ .bit by decide),
    h ⟨.checkExp,ρ⟩ (show Dom.checkExp ≠ .bit by decide),
    h ⟨.tweakExp,ρ⟩ (show Dom.tweakExp ≠ .bit by decide)⟩

theorem decisionLabels_header {V V' : View P} (hs : V.shared = V'.shared) (ht : V.tweakVal = V'.tweakVal)
    (ks : P.Row → ZMod 2 → P.KeyCoins) (p : P.Packet) (b : P.Row → ZMod 2) :
    labelsAt V ks p b = labelsAt V' ks p b ∧ diff V ks p = diff V' ks p := by
  constructor <;> funext j
  · simp only [labelsAt,branchLabel,hs,ht]
  · simp only [diff,branchLabel,hs,ht]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
