module

public import EchoOT.BatchOT.Model.Params

/-!
# The random oracle of the batch oblivious transfer

The protocol's oracle domains are independent. All except the packet hash form one typed
*main table*

  `Table P = (a : Addr P) → Val P a`,  `Addr P = Σ d : Dom, In P d`,  `Val P ⟨d, x⟩ = Out P d`,

with one domain `d` for each of: the row setup `Aᵢ`, the shared setup `D_U`, the address oracles
`H_{i,a}` and `F_{i,a}` (row and branch are part of the input), the check expansion, the tweak
expansion, the bit tags and the output hash. A uniform typed table is the uniform element of this
finite dependent function type, `𝔼 T : Table P`; its entries are independent and uniform on their
own value types. The coherent query gate of the generic layer reads the injective encoding
`gate T a = enc a.1 (T a) : BitVec w` through `Hybrid.queryGate`, as `FiatShamir` reads
`encode ∘ H`.

The packet hash `H_bind` is a second table `BindTable P = Packet P → BitVec wb`, uniform and
independent of the main table, with its own query registers. It is kept apart so that its
implementation can be replaced by an online extractor (`Model.Extraction`) without touching the
main table, and so that the main-table reprogramming lemmas see binding queries as fixed local
operations. The joint register space is `Regs P Z = Registers (Addr P) w (Work P Z)` with
`Work P Z = (Packet P × BitVec wb) × Z`.
-/

@[expose] public section

namespace EchoOT.BatchOT

/-- The oracle domains other than the packet hash. -/
inductive Dom
  | setupRow
  | setupShared
  | addrH
  | addrF
  | checkExp
  | tweakExp
  | bit
  | out
  deriving DecidableEq

instance : Fintype Dom :=
  Fintype.ofList [.setupRow, .setupShared, .addrH, .addrF, .checkExp, .tweakExp, .bit, .out]
    (by intro d; cases d <;> simp)

namespace Params

variable (P : Params)

/-- The input type of each domain. The session identifier is fixed and omitted. -/
abbrev In : Dom → Type
  | .setupRow => P.Row
  | .setupShared => Unit
  | .addrH => P.Row × ZMod 2 × P.Key × P.Pad
  | .addrF => P.Row × ZMod 2 × P.Pad
  | .checkExp => P.Seed
  | .tweakExp => P.Seed
  | .bit => P.Salt × P.Seed × P.Check × ZMod 2 × P.L
  | .out => P.OutSalt × Fin P.n × ZMod 2 × P.L

/-- The value type of each domain. -/
abbrev Out : Dom → Type
  | .setupRow => P.RowPub
  | .setupShared => P.SharedPub
  | .addrH => P.Pad
  | .addrF => P.Key
  | .checkExp => P.CheckVal
  | .tweakExp => P.TweakVal
  | .bit => ZMod 2
  | .out => P.M

instance inFintype : ∀ d, Fintype (P.In d) := by intro d; cases d <;> infer_instance
instance inDecEq : ∀ d, DecidableEq (P.In d) := by intro d; cases d <;> infer_instance
instance outFintype : ∀ d, Fintype (P.Out d) := by intro d; cases d <;> infer_instance

/-- Addresses of the main table. -/
abbrev Addr := Σ d : Dom, P.In d

/-- The value type at an address. -/
abbrev Val (a : P.Addr) : Type := P.Out a.1

/-- The typed main table. -/
abbrev Table := (a : P.Addr) → P.Val a

/-- The packet-hash table. -/
abbrev BindTable := P.Packet → BitVec P.wb

/-- The injective encoding of each value type into the common answer width. -/
def enc : (d : Dom) → P.Out d → BitVec P.w
  | .setupRow => P.encRowPub
  | .setupShared => P.encShared
  | .addrH => P.encPad
  | .addrF => P.encKey
  | .checkExp => P.encCheck
  | .tweakExp => P.encTweak
  | .bit => P.encBit
  | .out => P.encMsg

theorem enc_injective : ∀ d, Function.Injective (P.enc d)
  | .setupRow => P.encRowPub_injective
  | .setupShared => P.encShared_injective
  | .addrH => P.encPad_injective
  | .addrF => P.encKey_injective
  | .checkExp => P.encCheck_injective
  | .tweakExp => P.encTweak_injective
  | .bit => P.encBit_injective
  | .out => P.encMsg_injective

/-- The bit-string table queried by the coherent gate. -/
def gate (T : P.Table) : P.Addr → BitVec P.w := fun a => P.enc a.1 (T a)

/-! ### Typed reads and writes -/

variable {P}

def Table.setup (T : P.Table) (i : P.Row) : P.RowPub := T ⟨.setupRow, i⟩
def Table.shared (T : P.Table) : P.SharedPub := T ⟨.setupShared, ()⟩
def Table.addrH (T : P.Table) (i : P.Row) (a : ZMod 2) (t : P.Key) (d : P.Pad) : P.Pad :=
  T ⟨.addrH, (i, a, t, d)⟩
def Table.addrF (T : P.Table) (i : P.Row) (a : ZMod 2) (z : P.Pad) : P.Key := T ⟨.addrF, (i, a, z)⟩
def Table.checkExp (T : P.Table) (ρ : P.Seed) : P.CheckVal := T ⟨.checkExp, ρ⟩
def Table.tweakExp (T : P.Table) (ρ : P.Seed) : P.TweakVal := T ⟨.tweakExp, ρ⟩
def Table.bit (T : P.Table) (η : P.Salt) (ρ : P.Seed) (j : P.Check) (v : ZMod 2) (x : P.L) :
    ZMod 2 := T ⟨.bit, (η, ρ, j, v, x)⟩
def Table.out (T : P.Table) (ζ : P.OutSalt) (j : Fin P.n) (v : ZMod 2) (x : P.L) : P.M :=
  T ⟨.out, (ζ, j, v, x)⟩

/-- The check columns `a j` derived from seed `ρ`. -/
def Table.columns (T : P.Table) (ρ : P.Seed) : P.Check → P.Row → ZMod 2 :=
  P.column (T.checkExp ρ)

/-- The tweak `Γ` derived from seed `ρ`. -/
def Table.gamma (T : P.Table) (ρ : P.Seed) : P.L := P.tweak (T.tweakExp ρ)

/-- An oracle write of one typed entry. -/
def Table.write (T : P.Table) (d : Dom) (x : P.In d) (v : P.Out d) : P.Table :=
  Function.update T ⟨d, x⟩ v

/-! ### Seed-indexed slices -/

/-- The check seed an address is indexed by, if any. -/
def seedOf : P.Addr → Option P.Seed
  | ⟨.checkExp, ρ⟩ => some ρ
  | ⟨.tweakExp, ρ⟩ => some ρ
  | ⟨.bit, (_, ρ, _)⟩ => some ρ
  | _ => none

variable (P) in
/-- The entries refreshed when the receiver discloses `ρ` in flight 3: the check expansion and
the tweak expansion at `ρ`, and every bit tag with seed component `ρ`. -/
def seedSlice (ρ : P.Seed) : Finset P.Addr := Finset.univ.filter fun a => seedOf a = some ρ

theorem seedSlice_disjoint : Pairwise (Function.onFun Disjoint P.seedSlice) := by
  intro ρ ρ' h
  refine Finset.disjoint_left.mpr fun a ha ha' => h ?_
  simp only [seedSlice, Finset.mem_filter, Finset.mem_univ, true_and] at ha ha'
  exact Option.some_injective _ (ha.symm.trans ha')

end Params

end EchoOT.BatchOT
