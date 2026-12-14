import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderFirst

/-! # Word-stage assembly of the sender's first public flight -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkPorts M6SimQPT
open Turing.MultiTapeTM ComputableInPolyTime

variable {X Op : Type} [DecidableEq Op] [Finite Op] {i : X ↪ List Bool} {P : X → Params}
    (m : (a : X) → SenderRuntime.Memory (P a))
    (code : (a : X) → BitCode (Option (FS.Message (P a)) × SenderRuntime.Memory (P a)))
    (keyCode : (a : X) → BitCode ((P a).Row → ZMod 2 → (P a).Key))

def senderFirstPipeline
    (keys : (a : X) → FunctionOracleComp Op ((P a).Row → ZMod 2 → (P a).Key))
    (write : (a : X) → ((P a).Row → ZMod 2 → (P a).Key) → FunctionOracleComp Op Bool)
    (digest : (a : X) → FunctionOracleComp Op (BitVec (P a).wb))
    (a : X) : FunctionOracleComp Op (Option (FS.Message (P a)) × SenderRuntime.Memory (P a)) := do
  let k ← keys a
  if ← write a k then
    let dig ← digest a
    pure (senderFirstResult (m a) dig)
  else pure (none,m a)

def senderFirstStage
    {keys : (a : X) → FunctionOracleComp Op ((P a).Row → ZMod 2 → (P a).Key)}
    {write : (a : X) → ((P a).Row → ZMod 2 → (P a).Key) → FunctionOracleComp Op Bool}
    {digest : (a : X) → FunctionOracleComp Op (BitVec (P a).wb)}
    (fieldKeys : WordStage i keyCode keys)
    (fieldDigest : WordStage i (fun a => digestCode (P a)) digest)
    (put : X × List Bool → FunctionOracleComp Op Bool)
    (putPPT : IsOraclePPTOn (encProd i encBits) encBool put)
    (putEq : ∀ a key, put (a,word (keyCode a) key) = write a key)
    (finish : X × List Bool → List Bool)
    (finishPPT : ComputableInPolyTime finish (encProd i encBits) encBits)
    (finishEq : ∀ a dig, finish (a,word (digestCode (P a)) dig) = word (code a) (senderFirstResult (m a) dig))
    (quiet : ComputableInPolyTime (fun a => word (code a) (none,m a)) i encBits) :
    WordStage i code (senderFirstPipeline m keys write digest) := by
  let active : X → FunctionOracleComp Op (List Bool) :=
    fun a => (fun y => finish (a,y)) <$> fieldDigest.run a
  have activePPT : IsOraclePPTOn i encBits active := fieldDigest.ppt.map_with finishPPT
  let afterWrite (x : (X × List Bool) × Bool) : FunctionOracleComp Op (List Bool) :=
    if x.2 then active x.1.1 else pure (word (code x.1.1) (none,m x.1.1))
  have hProj : ComputableInPolyTime (fun x : (X × List Bool) × Bool => x.1.1)
      (encProd (encProd i encBits) encBool) i := by fun_prop
  have hIf : IsOraclePPTOn (encProd (encProd i encBits) encBool) encBits afterWrite :=
    IsOraclePPTOn.ite (ComputableInPolyTime.snd _ _) (activePPT.preprocess hProj) ((quiet.comp hProj).isOraclePPTOn)
  refine fieldKeys.bind (cz := code) _ (fun x => put x >>= fun ok => afterWrite (x,ok))
    (putPPT.bind_with hIf) fun a k => ?_
  rw [putEq,map_bind]
  apply bind_congr
  intro ok
  cases ok
  · rfl
  · simp only [afterWrite,ite_true,active,fieldDigest.exact,map_eq_pure_bind,bind_assoc,pure_bind]
    apply bind_congr
    intro dig
    rw [finishEq]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
