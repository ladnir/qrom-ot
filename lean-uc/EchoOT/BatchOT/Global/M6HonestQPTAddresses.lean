import EchoOT.BatchOT.Global.M6HonestQPTOrder

/-! # Row, check and output enumerators for the sparse real flights -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTAddresses

open EchoOT.BatchOT EchoOT.BatchOTq M6HonestQPTOrder

variable {P : Params}

private def enum {X : Type} {n : ℕ} (e : X ≃ Fin n) : List X :=
  (List.finRange n).map e.symm

private theorem mem_enum {X : Type} {n : ℕ} (e : X ≃ Fin n) (x : X) : x ∈ enum e := by
  simp [enum, List.mem_map, Equiv.symm_apply_eq]

private theorem image_enum {X : Type} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (f : X → P.Addr) :
    ((enum e).map f).toFinset = Finset.univ.image f := by
  ext z
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨x,mem_enum e x,h⟩⟩


private def pair {X Y : Type} {n m : ℕ} (e : X ≃ Fin n) (f : Y ≃ Fin m) : X × Y ≃ Fin (n*m) :=
  (Equiv.prodCongr e f).trans finProdFinEquiv

def packet (K : P.Flight1) : List P.Addr :=
  ((enum P.rowEnum).map fun i => ⟨.setupRow,i⟩) ++ [⟨.setupShared,()⟩] ++
    ((enum (pair P.rowEnum (Equiv.refl (ZMod 2)))).map fun (i,a) => ⟨.addrH,(i,a,(K i).1,(K i).2 a)⟩)

theorem packet_eq (K : P.Flight1) : (packet K).toFinset = packetReads K := by
  simp [packet, packetReads, List.toFinset_append, image_enum]

def packet₂ (K : P.Flight1) (T : P.Table) : List P.Addr :=
  (enum (pair P.rowEnum (Equiv.refl (ZMod 2)))).map fun (i,a) =>
    ⟨.addrF,(i,a,(K i).2 (a+1) + T.addrH i a (K i).1 ((K i).2 a))⟩

theorem packet₂_eq (K : P.Flight1) (T : P.Table) : (packet₂ K T).toFinset = packetReads₂ K T := by
  rw [packet₂, image_enum]
  rfl

def tag (ρ : P.Seed) : List P.Addr := [⟨.checkExp,ρ⟩,⟨.tweakExp,ρ⟩]

theorem tag_eq (ρ : P.Seed) : (tag ρ).toFinset = tagReads ρ := by
  simp [tag, tagReads]

def tag₂ (E : P.Check ≃ Fin (Fintype.card P.Check)) (c : SendCoins P) (ρ : P.Seed) (T : P.Table) :
    List P.Addr :=
  (enum (pair E (Equiv.refl (ZMod 2)))).map fun (j,a) =>
    ⟨.bit,(c.η,ρ,j,a,lam P.π (Sender.delta T c ρ) a (mix (T.columns ρ j) c.r))⟩

theorem tag₂_eq (E : P.Check ≃ Fin (Fintype.card P.Check)) (c : SendCoins P) (ρ : P.Seed) (T : P.Table) :
    (tag₂ E c ρ T).toFinset = tagReads₂ c ρ T := by
  rw [tag₂, image_enum]
  rfl

def sendPayload (c : SendCoins P) (st : P.Flight4 × P.L) (f5 : P.Flight5) : List P.Addr :=
  (enum (pair (Equiv.refl (Fin P.n)) (Equiv.refl (ZMod 2)))).map fun (j,a) =>
    ⟨.out, (c.ζ, j, a + f5.2 j, lam P.π st.2 (a + f5.2 j) (mix (P.outRow f5.1 j) c.r))⟩

theorem sendPayload_eq (c : SendCoins P) (st : P.Flight4 × P.L) (f5 : P.Flight5) :
    (sendPayload c st f5).toFinset = flight6Reads c st f5 := by
  rw [sendPayload, image_enum]
  rfl

def first (c : RecvCoins P) : List P.Addr :=
  ((enum P.rowEnum).map fun i => ⟨.setupRow,i⟩) ++
    ((enum P.rowEnum).map fun i => ⟨.addrF,(i,c.b i,c.z i)⟩)

theorem first_eq (c : RecvCoins P) : (first c).toFinset = flight1Reads c := by
  simp [first, flight1Reads, List.toFinset_append, image_enum]

def first₂ (c : RecvCoins P) (T : P.Table) : List P.Addr :=
  (enum P.rowEnum).map fun i =>
    ⟨.addrH,(i,c.b i,Receiver.key T c i - T.addrF i (c.b i) (c.z i),c.d i)⟩

theorem first₂_eq (c : RecvCoins P) (T : P.Table) : (first₂ c T).toFinset = flight1Reads₂ c T := by
  rw [first₂, image_enum]
  rfl

def check (c : RecvCoins P) : List P.Addr :=
  [⟨.setupShared,()⟩,⟨.tweakExp,c.ρ⟩,⟨.checkExp,c.ρ⟩]

theorem check_eq (c : RecvCoins P) : (check c).toFinset = flight4Reads c := by
  simp [check, flight4Reads]

def check₂ (E : P.Check ≃ Fin (Fintype.card P.Check)) (c : RecvCoins P) (f4 : P.Flight4)
    (T : P.Table) : List P.Addr :=
  (enum E).map fun j =>
    let lab := mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)
    ⟨.bit,(f4.1.1,c.ρ,j,P.π lab,lab)⟩

theorem check₂_eq (E : P.Check ≃ Fin (Fintype.card P.Check)) (c : RecvCoins P)
    (f4 : P.Flight4) (T : P.Table) : (check₂ E c f4 T).toFinset = flight4Reads₂ c f4 T := by
  rw [check₂, image_enum]
  rfl

def recvPayload (c : RecvCoins P) (σ : P.Choice) (lab : P.Row → P.L) (f6 : P.Flight6) :
    List P.Addr :=
  (enum (Equiv.refl (Fin P.n))).map fun j =>
    let y := mix (P.outRow c.ab j) lab
    ⟨.out,(f6.1,j,σ j + (σ j + P.π y),y)⟩

theorem recvPayload_eq (c : RecvCoins P) (σ : P.Choice) (lab : P.Row → P.L) (f6 : P.Flight6) :
    (recvPayload c σ lab f6).toFinset = outputReads c σ lab f6 := by
  rw [recvPayload, image_enum]
  rfl

end EchoOT.BatchOT.Global.M6HonestQPTAddresses
