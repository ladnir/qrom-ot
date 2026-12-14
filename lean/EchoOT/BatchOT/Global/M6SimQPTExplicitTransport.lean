import EchoOT.BatchOT.Global.M6SimQPTCertificate

/-! # Exact transport of simulator state words along a change of state representation -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {X Y : Type}

def transportCodec (c : WordCodec X) (e : X ≃ Y) : WordCodec Y where
  enc := e.symm.toEmbedding.trans c.enc
  decode := e ∘ c.decode
  decode_enc y := by simp [c.decode_enc]

@[simp] theorem transportCodec_enc (c : WordCodec X) (e : X ≃ Y) (x : X) :
    (transportCodec c e).enc (e x) = c.enc x := by
  simp [transportCodec]

@[simp] theorem transportCodec_decode (c : WordCodec X) (e : X ≃ Y) (b : List Bool) :
    (transportCodec c e).decode b = e (c.decode b) := rfl

@[simp] theorem transportCodec_normalize (c : WordCodec X) (e : X ≃ Y) (b : List Bool) :
    (transportCodec c e).enc ((transportCodec c e).decode b) = c.enc (c.decode b) := by
  rw [transportCodec_decode,transportCodec_enc]

theorem transportCodec_init (c : WordCodec X) (e : X ≃ Y) (sample : ProbComp X) :
    (transportCodec c e).enc <$> (e <$> sample) = c.enc <$> sample := by
  rw [Functor.map_map]
  exact congrArg (fun g => g <$> sample) (funext (transportCodec_enc c e))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
