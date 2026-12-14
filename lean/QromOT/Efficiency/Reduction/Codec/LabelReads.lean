import QromOT.Efficiency.Reduction.Codec.TableRead
import QromOT.Efficiency.Honest.RowNative

/-! The two global setup reads shared by the receiver label loop. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields)
open HonestQPTField HonestQPTAddrWord
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def fixedMain {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X) (P : Params)
    (d : Dom) (payload : Word) : Word :=
  fixedRead sid .main eval x (GlobalLayout.addressBits P Sid) P.w (addr P d payload)

theorem fixedMain_exact {X : Type} {P : Params} (sid : Sid) (eval : X → Word → Word)
    (x : X) (tab : Sid → FixedTables.Tables P)
    (exactEval : ∀ a : Key P, eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (d : Dom) (u : P.In d) :
    fixedMain sid eval x P d (word (inCode P d) u) = mainWord P d ((tab sid).main ⟨d,u⟩) := by
  rw [fixedMain,addr_exact]
  exact fixedRead_exact (F := fun _ : Unit => P) sid (fun _ => eval x) (fun _ => tab)
    (fun _ => exactEval) () ⟨.main,⟨d,u⟩⟩ (code P.Addr ⟨d,u⟩)
    (mainEnc P ⟨d,u⟩ ((tab sid).main ⟨d,u⟩)) rfl rfl

theorem fixedMain_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (d : Dom)
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    (lw : ComputableInPolyTime (fun k => bits (F k).Addr) encUnary encUnary)
    {x : Y → X} {k : Y → ℕ} {u : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hu : ComputableInPolyTime u i encBits) :
    ComputableInPolyTime (fun y => fixedMain sid eval (x y) (F (k y)) d (u y)) i encBits :=
  fixedRead_ppt sid .main he hx (aw.comp hk) (nw.comp hk) (addr_lift d lw hk hu)

theorem fixedDecodedLabel_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (x : X) (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (r : RecvCoins (F k)) (ρ : (F k).Seed) (p : (F k).Packet) (j : (F k).Row) :
    receiverDecodedRow A B k (fixedMain sid eval x (F k) .setupShared [])
      (word (T k).keygen (r.key j)) (word (F k).rowCtCode (p.2.2.2 j)) (word zmod2Code (r.b j))
      (word (F k).offsetCode ((F k).offset p.2.1 p.2.2.1 (r.b j)))
      (fixedMain sid eval x (F k) .tweakExp (word (F k).seedCode ρ)) =
      word (F k).labCode (Receiver.labels (tab sid).main r ρ p j) := by
  rw [show [] = word (inCode (F k) .setupShared) () from rfl,
    fixedMain_exact sid eval x tab exactEval .setupShared (),
    show word (F k).seedCode ρ = word (inCode (F k) .tweakExp) ρ from rfl,
    fixedMain_exact sid eval x tab exactEval .tweakExp ρ]
  exact receiverDecodedRow_exact A B k (tab sid).main r ρ p j

end QromOT.BatchOT.Global.CertifiedFixedCodec
