/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Filter166
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Double counting through a change of two table entries
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}
variable {w : Plan m V → ℕ}

/-- Any weight observable from previous answers may be used in the count. -/
def visible (w : Plan m V → ℕ) (l : List (Step m)) (A : Finset (Fin m)) :=
    ∀ σ τ, agrees σ τ l A → w τ = w σ

def faultCost (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m))
    (x y : Fin m) (u : ℕ) :=
  (if x ∈ simpleFault σ l A then u else 0) +
  (if y ∈ exposed σ l A then u else 0) + 2*(if y ∈ answers σ l x then u else 0)

theorem one_swap (vis : visible w l A) (r : y ∈ row V x) (σ : Plan m V) :
    (if reject σ l A x then w σ else 0) ≤
    (if x ∈ simpleFault σ l A then w σ else 0) +
    (if y ∈ exposed σ l A then w σ else 0) +
    (if y ∈ answers σ l x then w σ else 0) +
    (if y ∈ answers (exchange x y σ) l x then w (exchange x y σ) else 0) := by
  by_cases f : x ∈ simpleFault σ l A
  · rw [ite_eq_left f]
    split <;> omega
  by_cases g : y ∈ exposed σ l A
  · rw [ite_eq_left g]
    split <;> omega
  by_cases b : y ∈ answers σ l x
  · rw [ite_eq_left b]
    split <;> omega
  by_cases d : reject σ l A x
  · have c : x ∉ exposed σ l A :=
      fun i ↦ f (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr i))))
    have h := unchanged r c g
    rw [ite_eq_left d,ite_eq_left (reflected r (d.resolve_left f) b),vis _ _ h]
    omega
  · rw [ite_eq_right d]
    exact Nat.zero_le _

theorem sum_swap (vis : visible w l A) (r : y ∈ row V x) :
    (∑ σ, if reject σ l A x then w σ else 0) ≤
      ∑ σ, faultCost σ l A x y (w σ) := by
  have k := sum_le_sum (s:=univ) (fun σ _ ↦ one_swap vis r σ)
  have i := Equiv.sum_comp (exchange (V:=V) x y)
    (fun τ ↦ if y ∈ answers τ l x then w τ else 0)
  simp only [sum_add_distrib] at k
  rw [i] at k
  simp only [faultCost,sum_add_distrib,← mul_sum]
  omega

omit [NeZero m] in
theorem rows_sum (hv : 0 < V) (hm : m = V*V) (A : Finset (Fin m)) (u : ℕ) :
    (∑ x, ∑ y ∈ row V x, if y ∈ A then u else 0) = A.card * (V*u) := by
  have inner (x : Fin m) : (∑ y ∈ row V x, if y ∈ A then u else 0) =
      ∑ y ∈ A, if x ∈ row V y then u else 0 := by
    rw [← sum_filter,← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext y
    simp only [mem_filter,row,mem_univ,true_and]
    rw [eq_comm (a:=y.val / V),and_comm]
  simp_rw [inner]
  rw [sum_comm]
  apply sum_const_nat
  intro y _
  rw [Fintype.sum_extend_by_zero]
  rw [sum_const_nat (m:=u) (fun _ _ ↦ rfl),row_card hv hm]

theorem arc_bound (σ : Plan m V) (l : List (Step m)) (x : Fin m) (u : ℕ) :
    (∑ y ∈ row V x, if y ∈ answers σ l x then u else 0) ≤ l.length*u := by
  rw [← sum_filter,sum_const_nat (m:=u) (fun _ _ ↦ rfl)]
  apply Nat.mul_le_mul_right
  refine (card_le_card ?_).trans (answers_le σ l x)
  exact fun _ h ↦ (mem_filter.mp h).2

#print axioms sum_swap

end Cerny166
