import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import QromOT.Efficiency.Sampling.Held

/-! # Strict certificate for a reduction with an immutable input prefix -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Probability Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime CertifiedPrefix CertifiedHash
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {F : ℕ → Params} {O J : ℕ → Type} {L R : ∀ k, J k → Type}
    {cardR : ∀ k, J k → ℕ} (port : CertifiedSender.KeyReplyPort F)
    (iR : DepWordInterface R) (lendR : ∀ k i, L k i ≃ Fin (cardR k i))
    (G : ∀ k, Header (F k) → Closed (O k) (L k) (R k))
    (draw : ∀ k x, ProbComp (G k x).State)
    (codec : ∀ k x, WordCodec (G k x).State)
    (own : ∀ k, WirePos (O k))

def Stable (growth : PPTParam 0 → List Bool → ℕ) : Prop :=
  ∀ (p : PPTParam 0) (r : iR.Channel × List Bool)
    (x : Header (F p.secParam)) (m : (G p.secParam x).State),
    ∀ out ∈ OracleComp.support (bodyStep iR lendR G codec own p r x m),
      out.2.length ≤ ((codec p.secParam x).enc m).length + growth p r.2

theorem preserve_header {growth : PPTParam 0 → List Bool → ℕ}
    (h : Stable iR lendR G codec own growth)
    (p : PPTParam 0) (r : iR.Channel × List Bool)
    (s : (held G draw (parseHeader port) p.secParam p.corrupted).State)
    (out : List Bool × List Bool)
    (ho : out ∈ OracleComp.support (qWordHandleDep (held G draw (parseHeader port))
      closedWords iR emptyLend lendR own (heldCodec port G draw codec) p r
      ((heldCodec port G draw codec p.secParam p.corrupted).enc s))) :
    out.2.length ≤ ((heldCodec port G draw codec p.secParam p.corrupted).enc s).length +
      growth p r.2 := by
  obtain ⟨x,m⟩ := s
  rw [step_header,OracleComp.mem_supportWith_map_iff] at ho
  obtain ⟨u,hu,rfl⟩ := ho
  let w := (codec p.secParam x).enc m
  change u ∈ OracleComp.support (rawStep port iR lendR G codec own p r
    (joinHeader port p.secParam x w)) at hu
  have raw : rawStep port iR lendR G codec own p r (joinHeader port p.secParam x w) =
      bodyStep iR lendR G codec own p r x m := by
    simp only [rawStep,payload_join]
    refine (congrArg (fun y => bodyStep iR lendR G codec own p r y
      ((codec p.secParam y).decode w)) (parse_join port _ x w)).trans ?_
    unfold w
    rw [WordCodec.decode_enc]
  rw [raw] at hu
  have hb := h p r x m u hu
  change (joinHeader port p.secParam (parseHeader port p.secParam
    (joinHeader port p.secParam x w)) u.2).length ≤
      (joinHeader port p.secParam x w).length + growth p r.2
  rw [parse_join,joinHeader_length,joinHeader_length]
  unfold w
  omega

def controllerOfBody (err : ℕ → NNReal) (he : Negligible err)
    (hi : ∀ k x, CloseTo (G k x).init.eval (draw k x).eval (err k))
    (hn : port.UniformNormalization)
    (hd : DrawPPT port G draw codec)
    (hh : BodyPPT port iR lendR G codec own)
    (hc : ComputableInPolyTime (fun y : ℕ × List Bool =>
      let c := codec y.1 (parseHeader port y.1 y.2)
      c.enc (c.decode (payload y.2))) (encProd encUnary encBits) encBits)
    (hl : DepLift.HasLendCard 0 iR cardR)
    (growth : PPTParam 0 → List Bool → ℕ)
    (hg : PolyBounded (fun pair : PPTParam 0 × List Bool =>
      (encProd (encPPTParam 0) encBits pair).length) (fun pair => growth pair.1 pair.2))
    (hp : Stable iR lendR G codec own growth)
    (hel : ∀ k x q m, OracleComp.QueriesSatisfy IsElementaryReq (((G k x).handle q).run m)) :
    Controller port iR lendR G where
  draw := draw
  err := err
  negl := he
  init := hi
  cert := {
    codec := heldCodec port G draw codec
    own := own
    init := init_header port G draw codec (k := fun p : PPTParam 0 => p.secParam)
      (a := fun _ => []) hn hd (by fun_prop) (by fun_prop)
    handle := handle_header port iR lendR G draw codec own hn hh
    normalize := stateHeader_ppt port _ codec hn hc
    lendCard := hl
    growth := growth
    growth_poly := hg
    preserve := preserve_header port iR lendR G draw codec own hp
    elementary := fun k _ q ⟨x,m⟩ => (OracleComp.queriesSatisfy_map_iff _ _).mpr (hel k x q m) }
  boot := init_header port G draw codec (k := EnvParam.secParam) (a := EnvParam.aux)
    hn hd (by fun_prop) (by fun_prop)

end QromOT.BatchOT.Global.CertifiedFixed
