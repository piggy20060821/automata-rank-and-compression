/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import OddAction104
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Reducible without invariant lines, in all odd orders at least five
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Augmentation

namespace OddTable

variable {d : ℕ} [NeZero d] {K : Type*} [Field K]

def component (d : ℕ) (t : K) : Submodule K (Vec d K) where
  carrier := {v | ∀ i, v.val (some (i,true)) = t * v.val (some (i,false))}
  zero_mem' := by intro i; simp
  add_mem' {v w} h k := by
    intro i
    simp only [Submodule.coe_add,Pi.add_apply,mul_add,h i,k i]
  smul_mem' c v h := by
    intro i
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,h i]
    ring

theorem stable (d : ℕ) [NeZero d] {t : K} (ht : t^2+t+1=0) :
    Invariant (δ d) (component d t) := by
  intro a v h i
  cases a
  · change (action K (rot 1) v).val (some (i,true)) = t * (action K (rot 1) v).val (some (i,false))
    rw [move_value,move_value]
    exact h _
  change (action K fold v).val (some (i,true)) = t * (action K fold v).val (some (i,false))
  rw [fold_left,fold_right,h 0]
  by_cases e : i=1
  · rw [ite_eq_left e,ite_eq_left e]
    linear_combination v.val (some (0,false)) * ht
  simp [e]

theorem proper (d : ℕ) [NeZero d] (t : K) :
    component d t ≠ ⊥ ∧ component d t ≠ ⊤ := by
  let w : Vec d K := diff K (some (0,false)) none + t • diff K (some (0,true)) none
  have p : w ∈ component d t := by
    intro i
    by_cases e : i=0
    · subst i
      simp [w]
    simp [w,Ne.symm e]
  constructor
  · intro b
    rw [b,Submodule.mem_bot] at p
    have e := congrArg (fun z : Vec d K ↦ z.val (some (0,false))) p
    simp [w] at e
  intro all
  have u : diff K (some (0,true)) (none : Q d) ∈ component d t := by
    rw [all]
    exact Submodule.mem_top
  have v := u (0 : Fin d)
  simp at v

theorem reducible (d : ℕ) [NeZero d] : ¬ Irred ℂ (δ d) := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by decide : 0 < 2)
  let t := (y-1)/2
  have e : t^2+t+1=0 := by
    unfold t
    linear_combination hy / 4
  intro irr
  exact (irr _ (stable d e)).elim (proper d t).1 (proper d t).2

/-- The two transition functions are evaluated on Option (Fin d × Bool).
The eigenvector formulation excludes every complex invariant line. -/
theorem odd_no_line (hd : 2 ≤ d) :
    Fintype.card (Q d) = 2*d+1 ∧ Simple (δ d) ∧
    (∀ x y, ∃ w, run (δ d) w x = y) ∧
    rk (δ d) [false] = 2*d+1 ∧ rk (δ d) [true] = 3 ∧
    (∀ x y, run (δ d) [true,true] x = run (δ d) [true,true] y) ∧
    (¬ Irred ℂ (δ d)) ∧
    ∀ v : Vec d ℂ, (∀ a, ∃ c : ℂ, action ℂ (δ d a) v = c • v) → v = 0 :=
  ⟨size d,simple d,connected hd,rank_a d,rank_b d,
   fun x y ↦ (reset hd x).trans (reset hd y).symm,reducible d,no_line hd⟩

theorem five :
    Fintype.card (Q 2) = 5 ∧ Simple (δ 2) ∧
    (∀ x y, ∃ w, run (δ 2) w x = y) ∧
    rk (δ 2) [false] = 5 ∧ rk (δ 2) [true] = 3 ∧
    (∀ x y, run (δ 2) [true,true] x = run (δ 2) [true,true] y) ∧
    (¬ Irred ℂ (δ 2)) ∧
    ∀ v : Vec 2 ℂ, (∀ a, ∃ c : ℂ, action ℂ (δ 2 a) v = c • v) → v = 0 :=
  odd_no_line (d := 2) (by decide)

end OddTable

#print axioms OddTable.odd_no_line
#print axioms OddTable.five

end Cerny104
