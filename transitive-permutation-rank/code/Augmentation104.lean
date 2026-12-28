/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Intervals104
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# State differences and endomorphisms over any field
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]

/-- Congruence simplicity on the physical states. -/
def Simple (δ : A → Q → Q) : Prop :=
  ∀ s : Q → Q → Prop, Equivalence s → (∀ a x y, s x y → s (δ a x) (δ a y)) →
  (∃ x y, x ≠ y ∧ s x y) → ∀ x y, s x y

namespace Augmentation

def aug (Q K : Type*) [Fintype Q] [Field K] : Submodule K (Q → K) where
  carrier := {v | ∑ x, v x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    simp [sum_add_distrib,hx,hy]
  smul_mem' c x hx := by
    change ∑ i, x i = 0 at hx
    simp [← mul_sum,hx]

abbrev V (Q K : Type*) [Fintype Q] [Field K] := ↥(aug Q K)
abbrev Op (Q K : Type*) [Fintype Q] [Field K] := V Q K →ₗ[K] V Q K

def diff (K : Type*) [Field K] (x y : Q) : V Q K :=
  ⟨fun i ↦ (if x = i then 1 else 0) - (if y = i then 1 else 0),
    by simp [aug,sum_sub_distrib]⟩

@[simp] theorem diff_apply (x y z : Q) :
    (diff K x y).val z = (if x = z then 1 else 0) - (if y = z then 1 else 0) := rfl

@[simp] theorem diff_self (x : Q) : diff K x x = 0 := by
  apply Subtype.ext
  funext z
  simp

theorem diff_add (x y z : Q) : diff K x y + diff K y z = diff K x z := by
  apply Subtype.ext
  funext i
  simp only [Submodule.coe_add,Pi.add_apply,diff_apply]
  exact sub_add_sub_cancel _ _ _

theorem diff_symm (x y : Q) : diff K y x = -diff K x y := by
  apply Subtype.ext
  funext i
  simp

omit [DecidableEq Q] in
theorem total (v : V Q K) : ∑ i, v.val i = 0 := v.property

def action (K : Type*) [Field K] (f : Q → Q) : Op Q K where
  toFun v := ⟨fun z ↦ ∑ y, if f y = z then v.val y else 0, by
    change (∑ z, ∑ y, if f y = z then v.val y else 0) = 0
    rw [sum_comm]
    simpa using total v⟩
  map_add' v w := by
    apply Subtype.ext
    funext z
    simp only [Submodule.coe_add,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' c v := by
    apply Subtype.ext
    funext z
    simp [mul_sum]

theorem action_apply (f : Q → Q) (v : V Q K) (z : Q) :
    (action K f v).val z = ∑ y, if f y = z then v.val y else 0 := rfl

@[simp] theorem action_diff (f : Q → Q) (x y : Q) :
    action K f (diff K x y) = diff K (f x) (f y) := by
  apply Subtype.ext
  funext z
  rw [action_apply]
  have j (i : Q) :
      (if f i = z then (diff K x y).val i else 0) =
       (if x = i then (if f x = z then (1 : K) else 0) else 0) -
       (if y = i then (if f y = z then (1 : K) else 0) else 0) := by
    by_cases p : x = i <;> by_cases q : y = i <;> simp [p,q]
    split <;> simp
  simp_rw [j]
  rw [sum_sub_distrib]
  simp

theorem action_support (f : Q → Q) (v : V Q K) {z : Q} (nz : (action K f v).val z ≠ 0) :
    ∃ y, v.val y ≠ 0 ∧ f y = z := by
  by_contra! b
  apply nz
  rw [action_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  split
  · exact by_contra (fun n ↦ b i n (by assumption))
  rfl

/-- A mass-zero vector supported on two different coordinates is on their difference line. -/
theorem on_line (v : V Q K) {x y : Q} (ne : x ≠ y)
    (supp : ∀ z, z ≠ x → z ≠ y → v.val z = 0) : v = v.val x • diff K x y := by
  let w := v - v.val x • diff K x y
  have elsewhere (z : Q) (hz : z ≠ y) : w.val z = 0 := by
    by_cases e : z = x
    · subst z
      simp [w,ne.symm]
    simp [w,supp z e hz,Ne.symm e,Ne.symm hz]
  have py := total w
  rw [sum_eq_single y (fun z _ hy ↦ elsewhere z hy) (by simp)] at py
  apply sub_eq_zero.mp
  change w = 0
  apply Subtype.ext
  funext z
  by_cases e : z = y
  · subst z
    exact py
  exact elsewhere _ e

theorem expand (v : V Q K) (o : Q) :
    ∑ x, v.val x • diff K x o = v := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  funext z
  rw [sum_apply]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,diff_apply,
    mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  simp [Finset.sum_ite_irrel,total v]

theorem scalar_from_pairs (B : Op Q K) (l : K)
    (p : ∀ x y, B (diff K x y) = l • diff K x y) : ∀ v, B v = l • v := by
  intro v
  by_cases e : Nonempty Q
  · obtain ⟨o⟩ := e
    rw [← expand v o,map_sum,Finset.smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,p,smul_comm]
  apply Subtype.ext
  funext x
  exact (e ⟨x⟩).elim

end Augmentation

end Cerny104
