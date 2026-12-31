/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairPeriod179

/-!
# The last visible residual is either one-signed or a new pair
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

def Alone (δ : A → Q → Q) (b : A) (z : Q) :=
  ∀ i, ret (δ b) i = z → i = z

theorem residual_zero (cy : y ∈ periodicPts (δ b)) (cz : z ∈ periodicPts (δ b))
    (ne : y ≠ z) :
    (∀ i, residual δ b y z 0 i = 0) ↔ Alone δ b y ∧ Alone δ b z := by
  have iy : ret (δ b) y = y := clock_fixes _ cy
  have iz : ret (δ b) z = z := clock_fixes _ cz
  have eq (i : Q) : residual δ b y z 0 i =
      ((if ret (δ b) i = y then 1 else 0) - (if i = y then 1 else 0)) -
      ((if ret (δ b) i = z then 1 else 0) - (if i = z then 1 else 0)) := rfl
  constructor
  · intro h
    constructor
    · intro i hi
      by_contra bad
      have q := h i
      rw [eq,hi] at q
      have e : i ≠ z := by rintro rfl; exact ne (hi.symm.trans iz)
      simp [bad,ne,e] at q
    intro i hi
    by_contra bad
    have q := h i
    rw [eq,hi] at q
    have e : i ≠ y := by rintro rfl; exact ne (iy.symm.trans hi)
    simp [bad,ne.symm,e] at q
  rintro ⟨a,c⟩ i
  have hy : ret (δ b) i = y ↔ i = y := ⟨a i,by rintro rfl; exact iy⟩
  have hz : ret (δ b) i = z ↔ i = z := ⟨c i,by rintro rfl; exact iz⟩
  rw [eq,if_congr hy rfl rfl,if_congr hz rfl rfl,sub_self,sub_self,sub_self]

theorem residual_eval (δ : A → Q → Q) (b : A) (y z : Q) (m : ℕ) (i : Q) :
    residual δ b y z m i = residual δ b y z 0 ((δ b)^[m] i) := by
  simp only [residual,contrast,reps,ret_comm,iterate_zero_apply]

theorem residual_signed (cy : y ∈ periodicPts (δ b)) (cz : z ∈ periodicPts (δ b))
    (m : ℕ) : Signed (residual δ b y z m) := by
  intro i
  simp only [residual_eval δ b y z m i]
  generalize (δ b)^[m] i = v
  have iy : ret (δ b) y = y := clock_fixes _ cy
  have iz : ret (δ b) z = z := clock_fixes _ cz
  by_cases ey : v = y
  · left
    simp [residual,contrast,ey,iy]
  by_cases ez : v = z
  · left
    simp [residual,contrast,ez,iz]
  simp [residual,contrast,ey,ez]
  have trit (p q : Prop) [Decidable p] [Decidable q] :
      ((if p then (1:ℝ) else 0) - (if q then 1 else 0)) = 0 ∨
      ((if p then (1:ℝ) else 0) - (if q then 1 else 0)) = 1 ∨
      ((if p then (1:ℝ) else 0) - (if q then 1 else 0)) = -1 := by
    by_cases a : p <;> by_cases c : q <;> norm_num [a,c]
  exact trit (ret (δ b) v = y) (ret (δ b) v = z)

theorem residual_last (δ : A → Q → Q) (b : A) (y z : Q)
    (live : ∃ i, residual δ b y z 0 i ≠ 0) :
    ∃ m ≤ Fintype.card Q, (∃ i, residual δ b y z m i ≠ 0) ∧
      ∀ i, residual δ b y z m (δ b i) = 0 := by
  let S := (range (Fintype.card Q+1)).filter fun m ↦ ∃ i, residual δ b y z m i ≠ 0
  have m0 : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),live⟩
  let m := S.max' ⟨0,m0⟩
  have hm := mem_filter.mp (S.max'_mem ⟨0,m0⟩)
  have small : m < Fintype.card Q+1 := mem_range.mp hm.1
  have nonzero : ∃ i, residual δ b y z m i ≠ 0 := hm.2
  have lt : m < Fintype.card Q := by
    by_contra! h
    obtain ⟨i,hi⟩ := nonzero
    have eq : m = Fintype.card Q := by omega
    apply hi
    simp only [eq,residual,contrast,reps,ret_early,sub_self]
  refine ⟨m,lt.le,nonzero,fun i ↦ ?_⟩
  by_contra bad
  have step : m+1 ∈ S := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),i,?_⟩
    rwa [residual_eval,iterate_succ_apply,← residual_eval]
  have impossible : m+1 ≤ m := S.le_max' _ step
  omega

/-- If there is a noncyclic point in one of the two projected fibres,
the tested letter's own two omissions necessarily pass the smaller test. -/
theorem Balanced.branch (h : Balanced δ f (L+5*Fintype.card Q) e y z)
    (cy : y ∈ periodicPts (δ b)) (cz : z ∈ periodicPts (δ b))
    (ne : y ≠ z) (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β*Fintype.card Q ≤ mass f)
    (enough : Fintype.card Q ≤ L) (tiny : 4*e < β) :
    Alone δ b y ∧ Alone δ b z ∨
    ∃ i j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧ Balanced δ f L (4*e) i j := by
  by_cases yes : Alone δ b y ∧ Alone δ b z
  · exact Or.inl yes
  right
  rw [← residual_zero cy cz ne] at yes
  push Not at yes
  obtain ⟨m,lm,live,zero⟩ := residual_last δ b y z yes
  obtain ⟨i,j,neq,eq,_,_,pair⟩ :=
    pair_residual (residual_signed cy cz m) live zero defect sc nn mass_floor
      enough tiny (h.residual_bound cy cz m lm)
  exact ⟨i,j,neq,eq,pair⟩

#print axioms Balanced.branch

end Cerny179.Priced
