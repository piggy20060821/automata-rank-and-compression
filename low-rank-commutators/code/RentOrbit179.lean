/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import OneSide179

/-!
# An isolated last nonzero reading supplies a weighted orbit lower bound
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

def sampleSet (B : Finset Q) (D : Q → ℝ) := B.filter (fun z ↦ D z ≠ 0)

omit [Fintype Q] in
theorem side_revisit {a : Q → Q} (nn : 0 ≤ g) (sg : Signed D)
    (sub : S ⊆ sampleSet B D)
    (zero : D (a^[m] i) = 0) (same : onSide B (D ∘ a^[m]))
    (bound : sideCost g B i (D ∘ a^[m]) ≤ e) : overlapWeight a g S m ≤ e := by
  rw [overlapWeight]
  apply le_trans _ (strong_side same zero bound)
  have ub : S ⊆ B := sub.trans (filter_subset ..)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ub (fun z _ _ ↦
    mul_nonneg (nn z) (abs_nonneg _)))
  apply sum_le_sum
  intro z _
  rw [comp_apply]
  split
  next h =>
    have ne := (mem_filter.mp (sub h)).2
    rcases (sg _).resolve_left ne with q|q <;> norm_num [q]
  exact mul_nonneg (nn _) (abs_nonneg _)

omit [Fintype Q] in
theorem rent_orbit {a : Q → Q} {x : Q} (nn : 0 ≤ g) (sg : Signed D)
    (pe : 0 ≤ e) (sub : S ⊆ sampleSet B D)
    (cap : ∀ z ∈ S, g z ≤ 2*e)
    (path : ∀ z ∈ S, ∃ l < n, a^[l] x = z)
    (zero : ∀ j < n, D (a^[j+1] i) = 0)
    (same : ∀ j < n, onSide B (D ∘ a^[j+1]))
    (bound : ∀ j < n, sideCost g B i (D ∘ a^[j+1]) ≤ C) :
    (∑ z ∈ S, g z)^2 ≤ (∑ z ∈ S, g z)*(2*e) + 2*(n:ℝ)*C*(2*e) := by
  apply repeat_price (line_order path) nn (by positivity) cap
  exact fun j hj ↦ side_revisit nn sg sub (zero j hj) (same j hj) (bound j hj)

theorem wide_orbit (δ : A → Q → Q) (b : A) (S : Finset Q) (nn : 0 ≤ g)
    (sub : ∀ z ∈ S, ∃ i ∈ univ \ out δ [b], ∃ l < Fintype.card Q, (δ b)^[l] i = z)
    (dft : (univ \ out δ [b]).card ≤ d) (pos : 0 < ∑ z ∈ S, g z) :
    ∃ i : Q, ∃ U ⊆ S, (∀ z ∈ U, ∃ l < Fintype.card Q, (δ b)^[l] i = z) ∧
      (∑ z ∈ S,g z) ≤ d*(∑ z ∈ U, g z) := by
  let O := univ \ out δ [b]
  let V (x : Q) := S.filter fun z ↦ ∃ l < Fintype.card Q, (δ b)^[l] x = z
  let W (x : Q) := ∑ z ∈ V x,g z
  have p (x : Q) : 0 ≤ W x := sum_nonneg fun z _ ↦ nn z
  have total : ∑ z ∈ S,g z ≤ ∑ x ∈ O,W x := by
    simp only [W,V,sum_filter]
    rw [sum_comm (s:=O)]
    apply sum_le_sum
    intro z hz
    obtain ⟨x,m,h⟩ := sub z hz
    have low := single_le_sum (s:=O)
      (f:=fun x ↦ if ∃ l < Fintype.card Q, (δ b)^[l] x = z then g z else 0)
      (fun _ _ ↦ by split; exact nn _; exact le_rfl) m
    rwa [ite_eq_left h] at low
  have ne : O.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at total
    exact pos.not_ge total
  obtain ⟨x,_,mx⟩ := exists_max_image O W ne
  refine ⟨x,V x,filter_subset ..,fun _ m ↦ (mem_filter.mp m).2,?_⟩
  calc
    _ ≤ ∑ j ∈ O,W j := total
    _ ≤ ∑ _j ∈ O,W x := sum_le_sum mx
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dft) (p x)

#print axioms rent_orbit
#print axioms wide_orbit

end Cerny179.Priced
