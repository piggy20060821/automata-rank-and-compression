/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pages156

/-!
# A single exceptional edge dictionary covering all the sparse images
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Book

open Finset Cerny156.Crossing SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical
variable {Q : Type*} [DecidableEq Q] {q d n m D : ℕ} {C : Q → Q → Prop}
    {B P : Finset (Q × Q)} {Good : Finset Q → Prop} {X Y Z : Finset Q}
    {T : Finset (Q × Q × Q)}

def edges (C : Q → Q → Prop) (Y : Finset Q) :=
  (Y ×ˢ Y).filter (fun p ↦ C p.1 p.2)

variable [Fintype Q]

theorem Pages.bound (h : Pages C Good T) (low : ∀ Y, Good Y → (edges C Y).card ≤ D) :
    ((graph T).cliqueFinset 3).card ≤ Fintype.card Q*D := by
  choose Y good src using h.cuts
  let tag (z : Q) (a : Q × Q) := toTriangle (a.1,a.2,z)
  let imgs (z : Q) := (edges C (Y z)).image (tag z)
  have sub : (graph T).cliqueFinset 3 ⊆ univ.biUnion imgs := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,e,ab,ac,bc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c',hc'⟩ := Graph.in₀₁_iff.mp ab
    obtain ⟨b',hb'⟩ := Graph.in₀₂_iff.mp ac
    obtain ⟨a',ha'⟩ := Graph.in₁₂_iff.mp bc
    have hit : (a,b) ∈ edges C (Y c) := mem_filter.mpr
      ⟨mem_product.mpr ⟨(src c hb').1,(src c ha').2⟩,h.cheap hc'⟩
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨(a,b),hit,e⟩⟩
  have c (z : Q) (_ : z ∈ univ) : (imgs z).card ≤ D :=
    card_image_le.trans (low _ (good z))
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum c).trans (by simp)))

theorem Pages.dense (h : Pages C Good T) (low : ∀ Y, Good Y → (edges C Y).card ≤ D)
    (hd : 0 < d) (many : Fintype.card Q ≤ q*d) (sz : T.card = Fintype.card Q*q) :
    gain d * (Fintype.card Q : ℝ)^2 ≤ D := by
  classical
  have : ExplicitDisjoint T := h.explicit
  let n := Fintype.card Q
  let ε : ℝ := 1 / (9*(d:ℝ))
  have l : (n:ℝ) ≤ q * (d : ℝ) := by exact_mod_cast many
  have b : ε * ((n+n+n)^2 : ℕ) ≤ T.card := by
    rw [sz]
    push_cast
    unfold ε
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 9 * d)]
    change ((n:ℝ)+n+n)^2 ≤ 9*(d:ℝ)*(n*q)
    nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) n)]
  have a := (farFromTriangleFree T (ε:=ε) b).le_card_cliqueFinset
  rw [Fintype.card_sum,Fintype.card_sum,← add_assoc] at a
  have bound : triangleRemovalBound ε * (((n+n+n : ℕ) : ℝ))^3 ≤ (n:ℝ) * D :=
    a.trans (by exact_mod_cast h.bound low)
  push_cast at bound
  by_cases zero : n=0
  · change gain d * (n:ℝ)^2 ≤ D
    simp [zero]
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = triangleRemovalBound ε * ((n:ℝ)+n+n)^3 := by unfold gain ε n; ring
    _ ≤ _ := bound

/-- Only n*q physical pairs are set aside, across an arbitrary family
of images. The remaining pairs have a cover of size at most 2*q on
each separate image, with no dependence on the number of images. -/
theorem catalogue (hd : 0 < d) (many : Fintype.card Q ≤ q*d)
    (low : ∀ Y, Good Y → (edges C Y).card ≤ D)
    (small : (D : ℝ) < gain d * (Fintype.card Q : ℝ)^2) :
    ∃ B : Finset (Q × Q), B.card ≤ Fintype.card Q*q ∧
      ∀ Y, Good Y → Covered C B Y q := by
  by_contra bad
  push Not at bad
  obtain ⟨T,h,e,_⟩ := pages bad univ
  rw [card_univ] at e
  exact small.not_ge (h.dense low hd many e)

#print axioms catalogue

end Book

end Cerny156
