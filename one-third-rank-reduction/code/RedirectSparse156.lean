/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectRows156
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# A quantitative obstruction to repeatedly finding a fresh large induced matching
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open SimpleGraph SimpleGraph.TripartiteFromTriangles

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {C : Q → Q → Prop}
    {T : Finset (Q × Q × Q)} {q d : ℕ}

omit [Fintype Q] in
theorem Table.card_pairs (h : Table C T) : (pairs T).card = T.card := by
  apply card_image_of_injOn
  rintro ⟨a,b,c⟩ u ⟨x,y,z⟩ v e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [h.unique u v]

theorem Table.sparse (h : Table C T) (ε : ℝ)
    (large : 1 < triangleRemovalBound ε * (Fintype.card Q : ℝ)) :
    (T.card : ℝ) < ε * ((Fintype.card Q : ℝ) + Fintype.card Q + Fintype.card Q)^2 := by
  classical
  by_contra! contra
  have : ExplicitDisjoint T := h.explicit
  have : NoAccidental T := h.exact_triangles
  have l := (farFromTriangleFree T (ε:=ε) (by push_cast; exact contra)).le_card_cliqueFinset
  rw [card_triangles, Fintype.card_sum, Fintype.card_sum, ← add_assoc] at l
  let n := Fintype.card Q
  have b : T.card ≤ n*n := by
    rw [← h.card_pairs]
    simpa only [Fintype.card_prod] using card_le_univ (pairs T)
  have np : (0:ℝ) < n := by
    by_contra! ne
    have e : (n:ℝ) = 0 := le_antisymm ne (Nat.cast_nonneg _)
    change 1 < triangleRemovalBound ε * (n : ℝ) at large
    rw [e,mul_zero] at large
    exact (by norm_num : ¬ (1:ℝ)<0) large
  have pos : 0 < triangleRemovalBound ε := pos_of_mul_pos_left (lt_trans zero_lt_one large) np.le
  have x := mul_lt_mul_of_pos_right large (pow_pos np 2)
  change 1 * (n:ℝ)^2 < triangleRemovalBound ε * n * (n:ℝ)^2 at x
  rw [one_mul, mul_assoc, ← pow_succ'] at x
  have y : triangleRemovalBound ε * (n:ℝ)^3 ≤
      triangleRemovalBound ε * (((n + n + n : ℕ) : ℝ))^3 := by
    gcongr
    omega
  exact x.not_ge (y.trans (l.trans (by rw [pow_two]; exact_mod_cast b)))

/-- A sufficient size threshold for the matching obstruction with density 1/d. -/
def cutoff (d : ℕ) : ℕ := ⌊1 / triangleRemovalBound (1 / (9 * (d : ℝ)))⌋₊ + 1

theorem no_more (hd : 0 < d) (big : cutoff d ≤ Fintype.card Q)
    (many : Fintype.card Q ≤ q*d)
    (make : ∀ B : Finset (Q × Q), B.card ≤ Fintype.card Q * q →
       ∃ P : Finset (Q × Q), Row C P ∧ P.card = q ∧ ∀ p ∈ P, p ∉ B) : False := by
  obtain ⟨T,r,c,_⟩ := tables make univ
  rw [card_univ] at c
  let ε : ℝ := 1 / (9 * (d:ℝ))
  have pos : 0 < ε := by unfold ε; positivity
  have bound : 1 / triangleRemovalBound ε < Fintype.card Q := by
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast big)
  have g := r.sparse ε (by rw [mul_comm]; exact (div_lt_iff₀ (triangleRemovalBound_pos pos)).mp bound)
  rw [c] at g
  push_cast at g
  have l : (Fintype.card Q : ℝ) ≤ q * (d : ℝ) := by exact_mod_cast many
  apply g.not_ge
  unfold ε
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 9 * d)]
  nlinarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))]

#print axioms no_more

end Cerny156.Crossing
