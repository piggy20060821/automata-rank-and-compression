/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CyclePrice179

/-!
# A supported signed discrepancy on two omissions forces paired readings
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

/-- The same input is applied to the whole row, and the pair is fixed
independently of that input. -/
def Balanced (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (e : ℝ) (i j : Q) :=
  ∀ u : List A, u.length ≤ L → |act δ u f i - act δ u f j| ≤ e

def Signed (D : Q → ℝ) := ∀ z, D z = 0 ∨ D z = 1 ∨ D z = -1

variable {D : Q → ℝ}

theorem positive_sign (sg : Signed D) (live : ∃ z, D z ≠ 0)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β*Fintype.card Q ≤ mass f)
    (enough : Fintype.card Q ≤ L) (tiny : e < β)
    (quiet : ∀ u : List A, u.length ≤ L → |∑ z, act δ u f z * D z| ≤ e) :
    ∃ i, D i = 1 := by
  by_contra! no
  obtain ⟨i,hi⟩ := live
  have neg : D i = -1 := ((sg i).resolve_left hi).resolve_left (no i)
  obtain ⟨u,hu,large⟩ := route sc nn mass_floor i
  have q := (abs_le.mp (quiet u (hu.trans enough))).1
  have bound : ∑ z, act δ u f z * D z ≤ -act δ u f i := by
    rw [← add_sum_erase _ _ (mem_univ i),neg,mul_neg_one]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro z _
    apply mul_nonpos_of_nonneg_of_nonpos (act_nonneg δ u nn z)
    rcases sg z with m|m|m
    · exact m.le
    · exact (no z m).elim
    · rw [m]
      norm_num
  linarith only [q,bound,large,tiny]

theorem pair_residual (sg : Signed D) (live : ∃ z, D z ≠ 0)
    (zero : ∀ z, D (δ b z) = 0)
    (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β*Fintype.card Q ≤ mass f)
    (enough : Fintype.card Q ≤ L) (tiny : e < β)
    (quiet : ∀ u : List A, u.length ≤ L → |∑ z, act δ u f z * D z| ≤ e) :
    ∃ i j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧ D i = 1 ∧ D j = -1 ∧
      Balanced δ f L e i j := by
  obtain ⟨i,hi⟩ := positive_sign sg live sc nn mass_floor enough tiny quiet
  have neg : Signed (fun z ↦ -D z) := by
    intro z
    rcases sg z with q|q|q <;> simp [q]
  obtain ⟨j,hj⟩ := positive_sign neg ⟨i,by simp [hi]⟩ sc nn mass_floor enough tiny
    (fun u m ↦ by simpa only [mul_neg,sum_neg_distrib,abs_neg] using quiet u m)
  change -D j = 1 at hj
  have hneg : D j = -1 := by linarith only [hj]
  have ne : i ≠ j := by
    intro eq
    rw [eq] at hi
    linarith only [hi,hneg]
  let B := univ \ out δ [b]
  have outside (z : Q) (live : D z ≠ 0) : z ∈ B := by
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro m
    obtain ⟨a,_,hz⟩ := mem_go.mp m
    exact live (hz ▸ zero a)
  have eq : B = {i,j} := by
    symm
    apply eq_of_subset_of_card_le
    · have mi := outside i (by rw [hi]; norm_num)
      have mj := outside j (by rw [hneg]; norm_num)
      exact insert_subset mi (singleton_subset_iff.mpr mj)
    rw [card_pair ne]
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  refine ⟨i,j,ne,eq,hi,hneg,fun u lu ↦ ?_⟩
  have h := quiet u lu
  have restricted : (∑ z ∈ B, act δ u f z * D z) = ∑ z, act δ u f z * D z := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    have dz : D z = 0 := by_contra fun bad ↦ hz (outside z bad)
    rw [dz,mul_zero]
  rw [← restricted,eq,sum_pair ne,hi,hneg,mul_one,mul_neg_one,← sub_eq_add_neg] at h
  exact h

#print axioms pair_residual

end Cerny179.Priced
