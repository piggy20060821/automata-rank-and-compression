/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Scaling125
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Inclusion and exclusion of a family of genuine waiting times
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {P : Finset ℕ} {p q : Q} {b' : A}

/-- The total waiting time in a term of the inclusion-exclusion formula. -/
def delay (S : Finset ℕ) : ℕ := ∑ j ∈ S, j

/-- Alternating signs, with repeated exponents kept as separate experiments. -/
def coeff (S : Finset ℕ) : ℝ := (-1:ℝ) ^ S.card

/-- On a periodic input, one period in the list already cancels every term. -/
theorem vanishes {j : ℕ} (mem : j ∈ P) (g : ℕ → ℝ) (back : ∀ k, g (j+k) = g k) :
    (∑ S ∈ P.powerset, coeff S * g (delay S)) = 0 := by
  conv_lhs => arg 1; rw [← insert_erase mem]
  rw [sum_powerset_insert (notMem_erase j P),← sum_add_distrib]
  apply sum_eq_zero
  intro S m
  have out : j ∉ S := fun l ↦ notMem_erase j P (mem_powerset.mp m l)
  change coeff S * g (delay S) + coeff (insert j S) * g (delay (insert j S)) = 0
  have z : delay (insert j S) = j + delay S := sum_insert out
  rw [z,back]
  simp only [coeff,card_insert_of_notMem out,pow_succ]
  ring

/-- All nonempty waiting choices have positive length. -/
theorem wait_pos (positive : ∀ j ∈ P, 0 < j) {S} (m : S ∈ P.powerset) (e : S ≠ ∅) :
    0 < delay S := by
  obtain ⟨j,jm⟩ := nonempty_iff_ne_empty.mpr e
  exact (positive j (mem_powerset.mp m jm)).trans_le
    (single_le_sum (f:=id) (fun i _ ↦ Nat.zero_le i) jm)

/-- Only the row at p need not already be on a cycle.
The choice of the first word w and the other inputs is unrestricted. -/
structure Gate (δ : A → Q → Q) (w : List A) (b : A) (P : Finset ℕ) (p q : Q) :
    Prop where
  positive : ∀ j ∈ P, 0 < j
  hit : ∃ z, run δ w z = p
  join : δ b p = δ b q
  onCycle : ∃ j ∈ P, run δ (List.replicate j b) q = q
  rest : ∀ z, run δ w z ≠ p →
    ∃ j ∈ P, run δ (List.replicate j b) (run δ w z) = run δ w z

omit [Fintype Q] [DecidableEq Q] in
theorem on_cycle {j : ℕ} (m : j ∈ P) (z : run δ (List.replicate j b') x = x)
    (F : Q → ℝ) :
    ∑ S ∈ P.powerset, coeff S * F (run δ (List.replicate (delay S) b') x) = 0 := by
  apply vanishes m (fun k ↦ F (run δ (List.replicate k b') x))
  intro k
  rw [List.replicate_add,run_cat,Function.comp_apply,z]

omit [Fintype Q] [DecidableEq Q] in
theorem Gate.impulse (D : Gate δ w b' P p q) (F : Q → ℝ) :
    ∑ S ∈ P.powerset, coeff S * F (run δ (List.replicate (delay S) b') p) =
      F p - F q := by
  obtain ⟨j,m,t⟩ := D.onCycle
  have z := on_cycle m t F
  conv_lhs => rw [← sub_zero (∑ S ∈ P.powerset, _),← z]
  rw [← sum_sub_distrib,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [coeff,delay]
  intro S sm ne
  obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (wait_pos D.positive sm ne).ne'
  rw [eq,List.replicate_succ,run_cons,run_cons,D.join,sub_self]

omit [Fintype Q] in
/-- This signed combination is valid simultaneously on every starting state. -/
theorem Gate.routes (D : Gate δ w b' P p q) :
    Routes δ P.powerset coeff (fun S ↦ w ++ List.replicate (delay S) b')
      (fun x ↦ if run δ w x = p then 1 else 0) p q := by
  classical
  obtain ⟨y,hy⟩ := D.hit
  refine ⟨fun z ↦ ?_,⟨y,by simp [hy]⟩,fun x F ↦ ?_⟩
  · simp [ite_nonneg zero_le_one le_rfl]
  simp only [run_cat,Function.comp_apply]
  by_cases e : run δ w x = p
  · rw [ite_eq_left e,one_mul]
    simpa only [e] using D.impulse F
  obtain ⟨j,m,t⟩ := D.rest x e
  rw [ite_eq_right e,zero_mul]
  exact on_cycle m t F

end Cerny125
