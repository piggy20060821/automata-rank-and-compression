/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FieldPacking179

/-!
# Active coordinates may be discarded at the price of their total mass
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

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

variable {Y₀ : Finset Q}

theorem small_reading (nn : 0 ≤ g)
    (col : ∀ z, D z ∈ ({-1,0,1} : Finset ℝ))
    (off : ∀ z ∉ B, D z = 0) (S : Finset Q) :
    |∑ z ∈ S, g z * D z| ≤ |reading g D| + ∑ z ∈ B \ S, g z := by
  have eq : (∑ z ∈ S, g z * D z) + ∑ z ∈ B \ S, g z * D z = reading g D := by
    have dis : Disjoint S (B \ S) := disjoint_left.mpr (fun _ hi hj ↦ (mem_sdiff.mp hj).2 hi)
    rw [← sum_union dis]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have no : j ∉ B := by
      intro h
      by_cases js : j ∈ S
      · exact hj (mem_union_left _ js)
      exact hj (mem_union_right _ (mem_sdiff.mpr ⟨h,js⟩))
    rw [off _ no,mul_zero]
  rw [eq_sub_of_add_eq eq]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (nn i)]
  have h := col i
  simp only [mem_insert,mem_singleton] at h
  rcases h with a|a|a <;> simp [a]
  exact nn i

theorem Reserve.light_field (s : Reserve δ v p f Y₀ H T ε X η)
    (lu : u.length ≤ p.length+2*H) (raw : Focus δ w (act δ u f) i H X η)
    (lm : m ≤ Fintype.card Q) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (freq : ∀ y ∈ Y₀, Frequencies δ b K v y)
    (r : Precision d {-1,0,1} ρ) (px : 0 < X)
    (small : S.card ≤ d) (hi : i ∈ S)
    (pay : 2^(K+1)*η + (∑ z ∈ field δ b v Y₀ m \ S, act δ u f z) ≤ ρ*X) :
    ∃ g, Packed δ S i H g ∧ Across δ b v Y₀ m g := by
  have a : η ≤ ρ*X := by
    refine le_trans ?_ pay
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun z _ ↦ raw.nn z)
    exact le_mul_of_one_le_left s.pos.le (one_le_pow₀ (by norm_num))
  obtain ⟨g,pack,eq⟩ := raw.correct hi (r.all _ small) px r.pos r.small a
  refine ⟨g,pack,fun y hy ↦ all_taps _ _ _ ?_⟩
  intro t lt
  let D := tap (δ b) (atCut δ (t++v) y) m
  have col (z : Q) : D z ∈ ({-1,0,1} : Finset ℝ) := tap_ternary ..
  refine eq.equal (by simp [palette]) ?_ ?_ ?_
  · exact fun z _ ↦ mem_union_left _ (mem_union_right _ (col z))
  · exact fun z _ ↦ mem_union_right _ (mem_image_of_mem _ (col z))
  rw [rescale,abs_div,abs_of_pos px,div_le_iff₀ px]
  apply (small_reading raw.nn col (fun _ no ↦ field_outside no hy t) S).trans
  exact (add_le_add (s.tap_quiet hy cap (freq _ hy) lm lt u lu) le_rfl).trans pay

theorem Reserve.outside_mass (s : Reserve δ v p f Y₀ H T ε X η)
    (lu : u.length ≤ p.length+2*H) (raw : Focus δ w (act δ u f) i H X η)
    (lm : m ≤ Fintype.card Q) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (freq : ∀ y ∈ Y₀, Frequencies δ b K v y)
    (r : Precision d {-1,0,1} ρ) (px : 0 < X)
    (small : S.card ≤ d) (hi : i ∈ S) (hy : y ∈ Y₀)
    (yes : run δ (t++v) ((δ b)^[m] i) = y)
    (dark : ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y) :
    ρ*X < 2^(K+1)*η + ∑ z ∈ field δ b v Y₀ m \ S, act δ u f z := by
  by_contra! low
  obtain ⟨g,pack,h⟩ := s.light_field lu raw lm cap freq r px small hi low
  obtain ⟨j,_,_,hj⟩ := h.hit pack hy yes
  rw [ret_comm] at hj
  exact dark _ (ret_periodic _ _) hj

#print axioms Reserve.light_field
#print axioms Reserve.outside_mass

end Cerny179.Priced
