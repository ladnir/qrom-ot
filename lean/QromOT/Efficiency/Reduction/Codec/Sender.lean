import QromOT.Efficiency.Simulator.State
import QromOT.Security.FiatShamir.Key.Controller

/-! # Fixed-width private state of the corrupt-sender reduction -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows recvCoins receiverPhase)
open SimQPT (nonce digestCode both)

variable (P : Params)

def senderCoins (T : TapeFields P) (D : Fields P) : BitCode (FS.KeyMemory.Coins P) :=
  ((rows P zmod2Code).prod ((rows P T.keygen).prod ((nonce P).prod
    (P.seedCode.prod D.outSeed)))).transfer {
    toFun d := (d.b,d.kc,d.n,d.ρ,d.ab)
    invFun d := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2⟩
    left_inv := by intro d; cases d; rfl
    right_inv := by intro d; rfl }

def senderMemory (T : TapeFields P) (D : Fields P) : BitCode (FS.KeyMemory.Memory P) :=
  let msgs := option (message P D)
  ((recvCoins P T D).prod ((flight1Code P).prod ((option (choice P)).prod
    ((receiverPhase P D).prod (msgs.prod msgs))))).transfer {
      toFun m := (m.coins,m.keys,m.choice,m.phase,m.fromReceiver,m.fromSender)
      invFun m := ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,m.2.2.2.2.2⟩
      left_inv := by intro m; cases m; rfl
      right_inv := by intro m; rfl }

def senderPrefix (T : TapeFields P) (D : Fields P) :
    BitCode (FS.KeyMemory.Coins P × FS.KeyMemory.Memory P) :=
  (senderCoins P T D).prod (senderMemory P T D)

theorem senderCoins_width (T : TapeFields P) (D : Fields P) :
    (senderCoins P T D).width = Fintype.card P.Row +
      (Fintype.card P.Row * T.keygen.width + ((nonce P).width +
        (P.seedCode.width + D.outSeed.width))) := by
  simp [senderCoins, rows, zmod2Code, BitCode.prod_width, BitCode.pi_width]

theorem senderMemory_width (T : TapeFields P) (D : Fields P) :
    (senderMemory P T D).width = (recvCoins P T D).width +
      ((flight1Code P).width + ((option (choice P)).width +
        ((receiverPhase P D).width + ((option (message P D)).width +
          (option (message P D)).width)))) := rfl

theorem senderPrefix_width (T : TapeFields P) (D : Fields P) :
    (senderPrefix P T D).width = (senderCoins P T D).width + (senderMemory P T D).width := rfl

variable {P}

def senderStart (d : FS.KeyMemory.Coins P) : FS.KeyMemory.Coins P × FS.KeyMemory.Memory P :=
  (d,d.initial)

theorem senderPrefix_dec_start (T : TapeFields P) (D : Fields P) (d : FS.KeyMemory.Coins P) :
    (senderPrefix P T D).dec ((senderPrefix P T D).enc (senderStart d)) =
      some (senderStart d) := BitCode.dec_enc _ _

end QromOT.BatchOT.Global.CertifiedFixedCodec
