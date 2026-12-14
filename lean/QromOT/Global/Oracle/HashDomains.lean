import QromOT.Global.Oracle.SessionRouting
import QromOT.Protocol.FiatShamirProtocol

/-! # Routing the four Fiat--Shamir batch OT oracle ports

Each native network instruction changes only the quantum registers. -/
noncomputable section
namespace QromOT.BatchOT.Global
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq FS SessionRouting

inductive HashPort | main | bind | first | challenge
  deriving DecidableEq

instance : Fintype HashPort :=
  Fintype.ofList [.main, .bind, .first, .challenge] (by intro h; cases h <;> simp)

namespace HashPort
variable (P : Params)

def command : HashPort → FS.Query P
  | .main => .main | .bind => .bind | .first => .first | .challenge => .challenge

def inputBits : HashPort → ℕ
  | .main => bits P.Addr | .bind => bits P.Packet | .first => bits P.Flight1
  | .challenge => bits (Digests P)

def outputBits : HashPort → ℕ
  | .main => P.w | .bind | .first => P.wb | .challenge => bits P.Seed

/-- Native address decoders and answer encodings, including invalid wire values. -/
def answer (st : FS.State P) : (k : HashPort) → Word (inputBits P k) → Word (outputBits P k)
  | .main => mainFun P st.T
  | .bind => bindFun P st.bind
  | .first => onBits (fun x => bitVecEquiv P.wb (st.H.first x))
  | .challenge => onBits (fun x : Digests P => code P.Seed (st.H.challenge x))

def wires (k : HashPort) :
    Fin (inputBits P k + outputBits P k) ↪ Empty ⊕ FS.lend P (command P k) := by
  cases k <;> exact Function.Embedding.inr

/-- The actual real network instruction, on its actual lent wires. There is no
readiness hypothesis. The old state includes both mailboxes and all phase fields. -/
theorem network_hash (C : Finset (Fin 2)) (k : HashPort) (st : FS.State P) :
    FS.network C (command P k) st = (do
      let _ ← ProbOracleComp.query (.inl ⟨_,wires P k,.unitary (xorGate (answer P st k))⟩)
      pure (none,st)) := by
  cases k <;> rfl

/-- Coherent SID multiplexing on each concrete batch port. A foreign decoder
can keep the foreign SID; the target decoder produces a native port address. -/
theorem routed_hash {Sid Ref : Type*} [DecidableEq Sid] [Fintype Ref] [DecidableEq Ref]
    {a : ℕ} (st : FS.State P) (k : HashPort) (target : Sid) (sid : Word a → Option Sid)
    (dt df : Word a → Word (inputBits P k)) (foreign : Word (inputBits P k) → Word (outputBits P k))
    (ψ : Word (a + outputBits P k) × Ref → ℂ) :
    routed (fun x => (sid x).isSome && decide (sid x ≠ some target)) df foreign
      (routed (fun x => decide (sid x = some target)) dt (answer P st k) (prepare _ ψ)) =
      prepare _ (query (publicAnswer target sid dt df (answer P st k) foreign) ψ) :=
  sessionRouting_withReference _ _ _ _ _ _ _

end HashPort
end QromOT.BatchOT.Global
