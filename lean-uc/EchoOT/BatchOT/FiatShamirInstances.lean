import EchoOT.BatchOT.FiatShamirProtocol
import EchoOT.BatchOTq.Final.Batch169.Instance
import EchoOT.BatchOT.FiatShamirGrid
import EchoOT.BatchOT.Soft169.Security

/-! # Four-round real machines at the two paper parameter sets -/
namespace EchoOT.BatchOT.FS
open EchoOT.BatchOTq.Final.Batch169

private theorem nonemptyTable (P : Params) (out : ∀ d, Nonempty (P.Out d))
    (hw : P.w ≤ 3200 * 64) (cols : Words → Fin 3200 → P.Row → ZMod 2) :
    Nonempty (withGrid P hw cols).Table := by
  refine ⟨fun a => ?_⟩
  obtain ⟨d, x⟩ := a
  cases d with
  | setupRow => exact (out .setupRow).some
  | setupShared => exact (out .setupShared).some
  | addrH => exact (out .addrH).some
  | addrF => exact (out .addrF).some
  | checkExp => exact (0 : Words)
  | tweakExp => exact (out .tweakExp).some
  | bit => exact (out .bit).some
  | out => exact (out .out).some

instance referenceTableNonempty : Nonempty reference.Table := nonemptyTable Instance.batch169 nonempty_out169 (by decide) column
instance compactTableNonempty : Nonempty compact.Table :=
  nonemptyTable Soft169.profile (Soft169.out_nonempty (encode := Soft169.BCH.encode)
    (decode := Soft169.BCH.decode)) (by decide) column

noncomputable def referenceProtocol :=
  @protocol reference inferInstance instNonemptySeed169 instNonemptyOutSeed169 instNonemptyOdd169
    instNonemptySalt169 instNonemptyOffset169 instNonemptyOutSalt169 encS169 keyS169

noncomputable def compactProtocol :=
  @protocol compact inferInstance (inferInstanceAs (Nonempty Soft169.profile.Seed))
    (inferInstanceAs (Nonempty Soft169.profile.OutSeed))
    (inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1}))
    (inferInstanceAs (Nonempty Soft169.profile.Salt)) (inferInstanceAs (Nonempty Soft169.profile.Offset))
    (inferInstanceAs (Nonempty Soft169.profile.OutSalt)) Soft169.encS Soft169.keyS

end EchoOT.BatchOT.FS
