/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceNumbers179

/-!
# Removing erroneous columns while keeping the common terminal
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Priced

def Accurate (δ : A → Q → Q) (w : List A) (y : Q) (f : Q → ℝ) (T ε : ℝ) :=
  ∀ u, lengthCost u ≤ T → (act δ (u++w) f y - act δ w f y)^2 ≤ ε^2 * lengthCost u

theorem retained_costs (w z p : List A) (δ : A → Q → Q) (T ε τ : ℝ) (f g : Q → ℝ)
    {l : ℕ} (tl : τ ≤ 1)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card))
    (bad : 4*l*((out δ p).filter (Outlier δ T ε τ f g (w++p))).card ≤ Fintype.card Q) :
    ∃ Y : Finset Q, Fintype.card Q ≤ 4*l*Y.card ∧
    ∀ y ∈ Y, y ∈ out δ (w++p) ∧ y ∉ out δ (z++(w++p)) ∧
      Accurate δ (w++p) y f T ε := by
  let P := out δ p
  let U := P.filter (Outlier δ T ε τ f g (w++p))
  let R := out δ (z++(w++p))
  let Y := P \ (U ∪ R)
  have incl : P ⊆ Y ∪ (U ∪ R) := by
    intro x hx
    by_cases h : x ∈ U ∪ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have cnt : P.card ≤ Y.card + (U.card+(out δ z).card) := by
    have r : R.card ≤ (out δ z).card := by
      unfold R out
      rw [go_append]
      exact card_image_le
    exact (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left r _)) _))
  refine ⟨Y,?_,?_⟩
  · have t : (out δ p).card-(out δ z).card ≤ Y.card+U.card := by
      change P.card - _ ≤ _
      omega
    have b := gap.trans (Nat.mul_le_mul_left _ t)
    change 4*l*U.card ≤ _ at bad
    rw [Nat.mul_add] at b
    nlinarith only [b,bad]
  intro y hy
  obtain ⟨hY,hu⟩ := mem_sdiff.mp hy
  have f0 : ¬ Outlier δ T ε τ f g (w++p) y :=
    fun h ↦ hu (mem_union_left _ (mem_filter.mpr ⟨hY,h⟩))
  have x := not_or.mp f0
  refine ⟨?_,fun h ↦ hu (mem_union_right _ h),fun u hu ↦ (lt_of_not_ge ?_).le⟩
  · by_contra e
    have zz : act δ (w++p) g y = 0 := by
      rw [act_apply]
      exact sum_eq_zero fun t ht ↦ ite_eq_right fun he ↦ e (mem_go.mpr ⟨t,ht,he⟩)
    apply x.1
    rw [error,zz,zero_sub,abs_neg,abs_one]
    linarith
  exact fun h ↦ x.2 ⟨u,hu,h⟩

#print axioms retained_costs


end Priced

end Cerny179
