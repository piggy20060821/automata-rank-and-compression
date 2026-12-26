/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockIteration157

/-!
# A single activation gives terminal witnesses for arbitrary origin blocks
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

/-- If the entire first block is met after p, route a held label to an
origin of the desired outside point. Some member of the first block
remains present. This argument does not inspect the size of the block. -/
theorem pin_exclude (sc : TransitiveAction δ) (pin : Held δ h v a)
    (reserve : v.length + (Fintype.card Q - 1) ≤ H)
    (time : t + v.length + (Fintype.card Q - 1) ≤ T)
    (all : ∀ x ∈ I, ∀ y ∈ J, Mutual δ h L t x y) :
    Excludes δ H L T I J := by
  intro p pl keep y iy my
  obtain ⟨z,e⟩ := in_range.mp my
  obtain ⟨u,ul,f⟩ := pin.route sc z
  obtain ⟨x,ix,m⟩ := keep u (ul.trans reserve)
  have fy := f.append p
  rw [e] at fy
  exact (all x ix y iy).2 (u ++ p) (by rw [List.length_append]; omega) fy m

/-- Recover each requested pair separately. There is no condition on the
length of w, on internal mergers in a block, or on common marked sets. -/
theorem Pack.direct (pack : Pack δ H L T w X) (sc : TransitiveAction δ)
    (pin : Held δ h v a) (reserve : v.length + (Fintype.card Q - 1) ≤ H)
    (time : t + v.length + (Fintype.card Q - 1) ≤ T) :
    Apart δ h L t w X := by
  obtain ⟨D,src,sep⟩ := pack
  intro x ix y iy _
  by_contra no
  have e (b : Q) (ib : b ∈ D x) (z : Q) (iz : z ∈ D y) : Mutual δ h L t b z :=
    by_contra fun m ↦ no ⟨b,z,(src x ix).2 _ ib,(src y iy).2 _ iz,m⟩
  exact sep x ix y iy
    ⟨pin_exclude sc pin reserve time e,
     pin_exclude sc pin reserve time (fun b ib z iz ↦ (e z iz b ib).flip)⟩

#print axioms pin_exclude
#print axioms Pack.direct

end Cerny157.Block
