/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectLabeled156
public import RedirectDescent156

/-!
# Counting all cross edges forced by a simultaneous price decrease
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open SimpleGraph SimpleGraph.TripartiteFromTriangles

variable {Q E I : Type*} [Fintype Q] [DecidableEq Q] {X : Finset E} {Y : Finset I}
    {C : Q → Q → Prop} {f : E → I → Q × Q} {g q d : ℕ}
    {T : Finset (Q × Q × Q)} {D : Finset (E × E)}

/-- Every triangle, including an accidental one, has a real contributing
ordered pair of labels at the single physical cut for its row. -/
theorem Labeled.count (h : Labeled C X Y f T)
    (cross : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, C (f e i).1 (f r i).2 → (e,r) ∈ D) :
    ((graph T).cliqueFinset 3).card ≤ Fintype.card Q * D.card := by
  classical
  choose pos hi src using h.cuts
  let tag := fun p : Q × (E × E) ↦
      toTriangle ((f p.2.1 (pos p.1)).1,(f p.2.2 (pos p.1)).2,p.1)
  have sub : (graph T).cliqueFinset 3 ⊆ (univ ×ˢ D).image tag := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,e,ab,ac,bc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c',hc'⟩ := Graph.in₀₁_iff.mp ab
    obtain ⟨b',hb'⟩ := Graph.in₀₂_iff.mp ac
    obtain ⟨a',ha'⟩ := Graph.in₁₂_iff.mp bc
    obtain ⟨p,m,u⟩ := src c hb'
    obtain ⟨r,n,v⟩ := src c ha'
    have a : (p,r) ∈ D := cross _ m _ n _ (hi c) (by rw [u,v]; exact h.cheap hc')
    refine mem_image.mpr ⟨(c,p,r),mem_product.mpr ⟨mem_univ _,a⟩,?_⟩
    change toTriangle ((f p (pos c)).1,(f r (pos c)).2,c) = _
    rw [u,v]
    exact e
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product,card_univ]

/-- The dimensionless forcing constant in the sparse variant. -/
def gain (d : ℕ) : ℝ := 27 * triangleRemovalBound (1 / (9 * (d : ℝ)))

theorem gain_pos (hd : 0 < d) : 0 < gain d := by
  have z := triangleRemovalBound_pos (by positivity : 0 < 1 / (9 * (d : ℝ)))
  exact mul_pos (by norm_num) z

theorem Labeled.dense (h : Labeled C X Y f T) (inj : Injects X Y f)
    (cross : ∀ e ∈ X, ∀ r ∈ X, ∀ i ∈ Y, C (f e i).1 (f r i).2 → (e,r) ∈ D)
    (hd : 0 < d) (many : Fintype.card Q ≤ q*d) (sz : T.card = Fintype.card Q*q) :
    gain d * (Fintype.card Q : ℝ)^2 ≤ D.card := by
  classical
  have : ExplicitDisjoint T := h.explicit inj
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
  have bound : triangleRemovalBound ε * (((n+n+n : ℕ) : ℝ))^3 ≤ (n:ℝ) * D.card :=
    a.trans (by exact_mod_cast h.count cross)
  push_cast at bound
  by_cases zero : n=0
  · change gain d * (n:ℝ)^2 ≤ D.card
    simp [zero]
  have pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero zero
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = triangleRemovalBound ε * ((n:ℝ)+n+n)^3 := by unfold gain ε n; ring
    _ ≤ _ := bound

#print axioms Labeled.dense

end Cerny156.Crossing
