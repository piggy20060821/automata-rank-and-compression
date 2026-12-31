/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinGeom180

/-!
# A routed atom accounts for its whole projected basin
-/

@[expose] public section

noncomputable section

namespace Cerny180.Twin

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny179.Priced
variable {a q : Q} {Y₀ : Finset Q} {z₀ : List A} {τ γ α R J W : ℝ} {l M₀ r₀ k : ℕ}

omit [Fintype Q] [DecidableEq Q] in
theorem trit_mag (sd : Signed D) (z : Q) : |D z| ≤ 1 := by
  rcases sd z with h|h|h <;> norm_num [h]

omit [Fintype Q] in
theorem occupied (nn : 0 ≤ g) (mark : X ≤ g i) (hi : i ∈ S)
    (cap : (∑ z ∈ S,g z) ≤ X+e) (sd : Signed D) :
    |(∑ z ∈ S,g z*D z)-X*D i| ≤ e := by
  have h : |∑ z ∈ S.erase i, g z*D z| ≤ ∑ z ∈ S.erase i,g z := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro z _
    rw [abs_mul,abs_of_nonneg (nn z)]
    exact mul_le_of_le_one_right (nn z) (trit_mag sd z)
  have t : |(g i-X)*D i| ≤ g i-X := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr mark)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr mark) (trit_mag sd i)
  rw [← add_sum_erase _ _ hi,add_sub_right_comm,← sub_mul]
  rw [← add_sum_erase _ _ hi] at cap
  exact (abs_add_le _ _).trans ((add_le_add t h).trans (by linarith only [cap]))

theorem residual_sum (δ : A → Q → Q) (b : A) (i : Q) (g D : Q → ℝ)
    (off : ∀ z, ret (δ b) z = z → D z = 0) :
    reading g D = (∑ z ∈ basin δ b i, g z*D z) + ∑ z ∈ opposite δ b i, g z*D z := by
  have dis : Disjoint (basin δ b i) (opposite δ b i) :=
    disjoint_left.mpr fun _ h k ↦ (mem_filter.mp k).2.2 (mem_filter.mp h).2
  rw [← sum_union dis]
  symm
  apply sum_subset (subset_univ _)
  intro z _ hz
  have fix : ret (δ b) z = z := by
    by_contra bad
    apply hz
    by_cases eq : ret (δ b) z = ret (δ b) i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,bad,eq⟩)
  simp [off z fix]

theorem scaled_side (nn : 0 ≤ g) (px : 0 < X) (high : X ≤ g i)
    (cap : ∀ z, act δ (sweep δ b) g z ≤ X+e)
    (test : |reading g (tap (δ b) (atCut δ t y) 0)| ≤ e) :
    sideCost (fun z ↦ g z/X) (opposite δ b i) i (tap (δ b) (atCut δ t y) 0) ≤ 2*e/X := by
  let D := tap (δ b) (atCut δ t y) 0
  have r : |reading g D| ≤ e := test
  rw [residual_sum δ b i g D (by intro z hz; simp [D,tap,hz])] at r
  have h := occupied nn high (basin_here δ b i)
    (merged_cap nn cap (fun _ m ↦ (mem_filter.mp m).2)) (signed_cut δ b 0 t y)
  change |(∑ z ∈ basin δ b i, g z*D z)-X*D i| ≤ e at h
  change sideCost _ _ _ D ≤ _
  have eq (s : ℝ) : D i+s/X = (X*D i+s)/X := by field_simp
  rw [sideCost,rescale,eq]
  rw [abs_div,abs_of_pos px]
  apply div_le_div_of_nonneg_right _ px.le
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,(abs_le.mp r).1,
    (abs_le.mp r).2]

#print axioms scaled_side

end Cerny180.Twin
