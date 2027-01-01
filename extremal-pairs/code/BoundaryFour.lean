/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideConverse206

/-!
# The two threshold behaviours on four states

The false letter is the permutation. The first table follows the cycle
(1 2 4) of Casas and Montoya after subtracting one from their state names.
Use repeated entries in a tuple to check a single pair. Boolean recursion
examines both first letters and Lean's kernel checks each closed evaluation.
-/

@[expose] public section

namespace Cerny206.Four

open Cerny104 Cerny202.Pressure Cerny206.Wide

/-- Every word shorter than the budget leaves a nonconstant tuple. -/
def survives {Q : Type*} [DecidableEq Q] (δ : Bool → Q → Q) :
    ℕ → Q → Q → Q → Q → Bool
  | 0, _, _, _, _ => true
  | k+1, x, y, z, t =>
    !(decide (x = y ∧ y = z ∧ z = t)) &&
    survives δ k (δ false x) (δ false y) (δ false z) (δ false t) &&
    survives δ k (δ true x) (δ true y) (δ true z) (δ true t)

theorem survives_bound {Q : Type*} [DecidableEq Q] {δ : Bool → Q → Q}
    {k : ℕ} {x y z t : Q} (h : survives δ k x y z t = true)
    (w : List Bool) (e : run δ w x = run δ w y ∧
      run δ w y = run δ w z ∧ run δ w z = run δ w t) : k ≤ w.length := by
  induction k generalizing w x y z t with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [survives, Bool.and_eq_true] at h
    cases w with
    | nil =>
      change x = y ∧ y = z ∧ z = t at e
      have b := h.1.1
      simp [e] at b
    | cons a w =>
      rw [List.length_cons]
      cases a
      · exact Nat.succ_le_succ (ih h.1.2 w e)
      · exact Nat.succ_le_succ (ih h.2 w e)

/-- The table 1320, 0232 of Casas and Montoya, in zero-based labels. -/
def first (b : Bool) (i : Fin 4) : Fin 4 :=
  if b then (if i = 0 then 0 else if i = 2 then 3 else 2)
  else (if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 2 else 0)

/-- The table 1230, 0210. -/
def second (b : Bool) (i : Fin 4) : Fin 4 :=
  if b then (if i = 1 then 2 else if i = 2 then 1 else 0) else i + 1

theorem check_pair {δ : Bool → Fin 4 → Fin 4} {x y : Fin 4} {k : ℕ}
    (w : List Bool) (l : w.length = k) (e : run δ w x = run δ w y)
    (h : survives δ k x y x y = true) : ExactPair δ x y k :=
  ⟨⟨w,l,e⟩,fun v eq ↦ survives_bound h v ⟨eq,eq.symm,eq⟩⟩

theorem check_full {δ : Bool → Fin 4 → Fin 4} {k : ℕ}
    (w : List Bool) (l : w.length = k) (e : ∀ i : Fin 4, run δ w i = run δ w 0)
    (h : survives δ k 0 1 2 3 = true) : Threshold δ k :=
  ⟨⟨w,l,fun x y ↦ (e x).trans (e y).symm⟩,
    fun v eq ↦ survives_bound h v ⟨eq 0 1,eq 1 2,eq 2 3⟩⟩

/-- A noncircular example has the maximal pair time and reset time nine. -/
theorem first_result : ExactPair first 1 2 6 ∧ Threshold first 9 := by
  constructor
  · exact check_pair [false,false,true,false,false,true] rfl rfl (by decide +kernel)
  · exact check_full [true,false,false,true,false,true,false,false,true]
      rfl (by decide +kernel) (by decide +kernel)

/-- The maximal pair time alone does not force reset time nine at order four. -/
theorem second_result : ExactPair second 1 3 6 ∧ Threshold second 8 := by
  constructor
  · exact check_pair [false,true,false,false,false,true] rfl rfl (by decide +kernel)
  · exact check_full [true,false,false,true,false,false,false,true]
      rfl (by decide +kernel) (by decide +kernel)

#print axioms first_result
#print axioms second_result

end Cerny206.Four
