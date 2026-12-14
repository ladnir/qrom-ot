import QromOT.Global.Oracle.HashDomains
import QromOT.Security.FiatShamir.Passive.Reads

/-! # Routing the four Fiat--Shamir batch OT oracle ports

These statements use the actual network and passive cache handlers. An oracle
call has a quantum effect. It produces no protocol packet; on a cold passive
adapter it may also prepare private data before returning. -/
noncomputable section
namespace QromOT.BatchOT.Global
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq FS SessionRouting

namespace Passive
variable {P : Params}
open FS.PassiveExchange (Stage)
open FS.PassiveReads (Cache Small)

abbrev View (P : Params) := Stage × Option (FS.Message P) × Option (FS.Message P)

/-- Public delivery cursor and the two mailboxes. A cold cache has never delivered keys. -/
def view : Cache P → View P
  | none => (.keys,none,none)
  | some s => (s.stage,s.fromSender,s.fromReceiver)

private theorem prepare_view {V α : Type} (c : Cache P)
    (k : Small P → View P → ProbOracleComp (FS.PassiveReads.Ports P V) α) :
    (FS.PassiveReads.prepare c >>= fun s => k s (view (some s))) =
    (FS.PassiveReads.prepare c >>= fun s => k s (view c)) := by
  cases c with
  | some s => rfl
  | none =>
    simp only [FS.PassiveReads.prepare, bind_assoc]
    apply congrArg (_ >>= ·)
    funext p
    cases p <;> simp [FS.PassiveReads.install, view]

private theorem net_result {α : Type} (h : HashPort) (s : Small P)
    (k : FS.ReceiverExchange.OuterRep P × Small P →
      ProbOracleComp (FS.PassiveReads.Ports P (Empty ⊕ FS.lend P (h.command P))) α) :
    (FS.PassiveReads.net (h.command P) s >>= k) =
    (FS.PassiveReads.net (h.command P) s >>= fun _ => k (.inr none,s)) := by
  cases h <;>
    simp [HashPort.command, FS.PassiveReads.net, FS.PassiveReads.inner] <;>
    erw [bind_map_left]

/-- For every continuation, observing the packet and public state after a
hash call gives the same program as reporting no packet and the old public
state. The continuation still receives the *actual* new private cache. -/
theorem cached_hash_observation {α : Type} (h : HashPort) (c : Cache P)
    (k : Cache P → FS.ReceiverExchange.OuterRep P → View P →
      ProbOracleComp (FS.PassiveReads.Ports P (Empty ⊕ FS.lend P (h.command P))) α) :
    (FS.PassiveReads.cached (h.command P) c >>= fun (r,t) => k t r (view t)) =
    (FS.PassiveReads.cached (h.command P) c >>= fun (_,t) => k t (.inr none) (view c)) := by
  simp only [FS.PassiveReads.cached, bind_assoc, pure_bind]
  calc
    _ = (FS.PassiveReads.prepare c >>= fun s =>
        FS.PassiveReads.net (h.command P) s >>= fun _ => k (some s) (.inr none) (view (some s))) := by
      apply congrArg (_ >>= ·)
      funext s
      exact net_result h s _
    _ = (FS.PassiveReads.prepare c >>= fun s =>
        FS.PassiveReads.net (h.command P) s >>= fun _ => k (some s) (.inr none) (view c)) :=
      prepare_view c (fun s v => FS.PassiveReads.net (h.command P) s >>= fun _ => k (some s) (.inr none) v)
    _ = _ := by
      apply congrArg (_ >>= ·)
      funext s
      exact (net_result h s (fun t => k (some t.2) (.inr none) (view c))).symm

end Passive

namespace Passive
variable {P : Params} {W : Type}

/-- Place each native port on the caller's wires; no delivery or scheduler
operation is inserted between port calls. -/
abbrev Placement (P : Params) (W : Type) :=
  (h : HashPort) → (Empty ⊕ FS.lend P (h.command P)) ↪ W

private def placed (e : Placement P W) (h : HashPort) (c : FS.PassiveReads.Cache P) :=
  ProbOracleComp.simulate (wireMap (e h)) (FS.PassiveReads.cached (h.command P) c)

private theorem placed_observation {α : Type} (e : Placement P W) (h : HashPort)
    (c : FS.PassiveReads.Cache P)
    (k : FS.PassiveReads.Cache P → FS.ReceiverExchange.OuterRep P → View P →
      ProbOracleComp (FS.PassiveReads.Ports P W) α) :
    (placed e h c >>= fun (r,t) => k t r (view t)) =
    (placed e h c >>= fun (_,t) => k t (.inr none) (view c)) := by
  have localEq := cached_hash_observation h c (fun t r v => pure (t,r,v))
  have hw := congrArg (ProbOracleComp.simulate (wireMap (e h))) localEq
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure] at hw
  have post := congrArg (fun z => z >>= fun (t,r,v) => k t r v) hw
  simpa only [placed,bind_assoc,pure_bind] using post

abbrev Observation (P : Params) := FS.ReceiverExchange.OuterRep P × View P

/-- A caller records the response and public state after each native query
while the private cache is threaded through the sequence. -/
def observe (e : Placement P W) : List HashPort → FS.PassiveReads.Cache P →
    ProbOracleComp (FS.PassiveReads.Ports P W) (List (Observation P) × FS.PassiveReads.Cache P)
  | [], c => pure ([],c)
  | h :: hs, c => do
    let (r,t) ← placed e h c
    let (trace,f) ← observe e hs t
    return ((r,view t)::trace,f)

theorem observe_hashes {α : Type} (e : Placement P W) (hs : List HashPort)
    (c : FS.PassiveReads.Cache P)
    (k : List (Observation P) → FS.PassiveReads.Cache P → ProbOracleComp (FS.PassiveReads.Ports P W) α) :
    (observe e hs c >>= fun (tr,t) => k tr t) =
    (observe e hs c >>= fun (_,t) => k (List.replicate hs.length (.inr none,view c)) t) := by
  induction hs generalizing c k with
  | nil => simp [observe]
  | cons h hs ih =>
    simp only [observe,bind_assoc,pure_bind,List.length_cons,List.replicate_succ]
    calc
      _ = (placed e h c >>= fun (r,t) => observe e hs t >>= fun z =>
          k ((r,view t)::List.replicate hs.length (.inr none,view t)) z.2) := by
        apply congrArg (_ >>= ·)
        funext z
        exact ih z.2 (fun tr f => k ((z.1,view z.2)::tr) f)
      _ = _ := placed_observation e h c (fun t r v => observe e hs t >>= fun z =>
        k ((r,v)::List.replicate hs.length (.inr none,v)) z.2)

/-- The actual cold-cache path of one four-port query. Even its intermediate
observations show empty mailboxes and a delivery cursor waiting for keys. -/
theorem four_hashes_before_setup {α : Type} (e : Placement P W)
    (k : List (Observation P) → FS.PassiveReads.Cache P → ProbOracleComp (FS.PassiveReads.Ports P W) α) :
    (observe e [.main,.bind,.first,.challenge] none >>= fun (tr,t) => k tr t) =
    (observe e [.main,.bind,.first,.challenge] none >>= fun (_,t) =>
      k (List.replicate 4 (.inr none,.keys,none,none)) t) :=
  observe_hashes e _ none k

end Passive

/-- An effectful instruction returns the stated value to every continuation.
The instruction still executes on both sides of the equality. -/
def Returns {m : Type → Type} [Monad m] {α : Type} (p : m α) (v : α) : Prop :=
  ∀ {β : Type} (k : α → m β), (p >>= k) = (p >>= fun _ => k v)

private theorem returns_after {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (p : m α) (v : β) : Returns (p >>= fun _ => pure v) v := by
  intro γ k
  simp only [bind_assoc, pure_bind]

private theorem returns_after_two {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    (p : m α) (q : m β) (v : γ) : Returns (p >>= fun _ => q >>= fun _ => pure v) v := by
  intro δ k
  simp only [bind_assoc, pure_bind]

namespace Corrupt
variable {P : Params}

/-- The corrupt-sender oracle controller keeps even its private phase and mailboxes. -/
theorem sender_hash [Nonempty P.Table] [Nonempty P.OutSeed]
    (cfg : CorruptSender.SimConfig P) (h : HashPort) (s : SenderReads.Memory P) :
    Returns (SenderReads.net cfg (h.command P) s) (.inr none,s) := by
  cases h <;> exact returns_after _ _

/-- No hash command modifies the corrupt-receiver adapter's mailbox. -/
theorem receiver_hash (h : HashPort) (s : ExtraReads.Receiver.Mail P) :
    Returns (ExtraReads.Receiver.net (h.command P) s) (.inr none,s) := by
  cases h <;> exact returns_after _ _

/-- The two hash arms forwarded by the receiver adapter preserve the inner
delivery phase too, on both sides of the packet-digest programming event. -/
theorem receiver_inner_hash [Nonempty P.Table] [Nonempty P.Offset]
    (enc : ProbComp P.EncCoins) (q : CohQ) (s : Compact.ReceiverCore.Memory P) :
    Returns (Compact.ReceiverCore.net enc (.ro q) s) (.inr none,s) := by
  cases q with
  | mainQuery => exact returns_after _ _
  | bindQuery =>
    cases h : s.programmed with
    | none =>
      simp only [Compact.ReceiverCore.net,h]
      exact returns_after _ _
    | some pkt =>
      simp only [Compact.ReceiverCore.net,h]
      exact returns_after_two _ _ _

/-- With both parties corrupt the relay keeps both mailboxes unchanged. -/
theorem both_hash (h : HashPort) (s : Both.Local P) :
    Returns (Both.net (h.command P) s) (.inr none,s) := by
  cases h <;> exact returns_after _ _

end Corrupt
end QromOT.BatchOT.Global
