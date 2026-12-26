/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockBasis157

/-!
# Three short marks at the last cut
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem mark (sc : TransitiveAction δ) (nw : W.Nonempty)
    (m : y ∈ out δ (q ++ p)) :
    ∃ u, u.length ≤ Fintype.card Q ∧ y ∈ go δ (forced δ W (u ++ q)) p := by
  rw [out_append] at m
  obtain ⟨z,i,rfl⟩ := mem_go.mp m
  obtain ⟨u,l,g⟩ := force_one sc nw i
  exact ⟨u,l,run_mem g _ _⟩

theorem NoTri.late (tri : NoTri δ h L M W) (budget : p.length + t ≤ M)
    (short : q.length ≤ 3 * Fintype.card Q)
    (ix : x ∈ go δ (forced δ W q) p)
    (iy : y ∈ go δ (forced δ W q) p)
    (iz : z ∈ go δ (forced δ W q) p)
    (xy : Mutual δ h L t x y) (xz : Mutual δ h L t x z)
    (yz : Mutual δ h L t y z) : False := by
  obtain ⟨a,ia,rfl⟩ := mem_go.mp ix
  obtain ⟨b,ib,rfl⟩ := mem_go.mp iy
  obtain ⟨c,ic,rfl⟩ := mem_go.mp iz
  exact tri q short _ ia _ ib _ ic (xy.pull.more budget) (xz.pull.more budget)
    (yz.pull.more budget)

/-- Once the outside label and one member of the block have been marked,
any other present member would admit a third mark. -/
theorem NoTri.unique (tri : NoTri δ h L M W) (sc : TransitiveAction δ)
    (nw : W.Nonempty) (budget : p.length + t ≤ M)
    (short : q.length ≤ 2 * Fintype.card Q)
    (ix : x ∈ I) (fx : x ∈ go δ (forced δ W q) p)
    (fy : y ∈ go δ (forced δ W q) p)
    (clique : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Mutual δ h L t a b)
    (all : ∀ a ∈ I, Mutual δ h L t a y)
    (iz : z ∈ I) (hit : z ∈ out δ (q ++ p)) : z = x := by
  by_contra ne
  obtain ⟨u,ul,fz⟩ := mark sc nw hit
  have sub := go_mono δ (forced_more δ W u q) p
  exact tri.late budget (by rw [List.length_append]; omega) (sub fx) (sub fy) fz
    (all _ ix) (clique _ ix _ iz (Ne.symm ne)) (all _ iz).flip

theorem Kept.only (keep : Kept δ H p I) (budget : h + q.length ≤ H)
    (each : ∀ z ∈ I, z ∈ out δ (q ++ p) → z = x) : Held δ h (q ++ p) x := by
  intro u ul
  obtain ⟨a,ia,e⟩ := keep (u ++ q) (by rw [List.length_append]; omega)
  rw [List.append_assoc] at e
  exact (each _ ia (left_sub _ _ _ e)) ▸ e

#print axioms NoTri.unique
#print axioms Kept.only

end Cerny157.Block
