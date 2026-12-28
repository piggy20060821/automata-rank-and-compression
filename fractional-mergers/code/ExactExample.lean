/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TwoStepFamily

/-!
# The exact optimum for the two-step family
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {Q : Type} [DecidableEq Q] [Fintype Q] {σ : Q → Q} {k n : ℕ}

theorem one_exception_fraction (hk : 2 ≤ k) (kn : k < n) :
    ((n-1).choose k:ℝ)/n.choose k = ((n-k:ℕ):ℝ)/n := by
  have cp := Nat.choose_pos kn.le
  have np : 0 < n := by omega
  have e := Nat.choose_mul_succ_eq (n-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (((n-k:ℕ):ℝ))]
  exact_mod_cast e

theorem exception_lower (move : ∀ x, σ x ≠ x) (num : Fintype.card Q = n)
    (hk : 2 ≤ k) (kn : k < n) :
    min 2 ((n:ℝ)/((n-k:ℕ):ℝ)) ≤ cost (exceptionMap σ) k := by
  have s := (exception_short move num (by omega)).1
  obtain ⟨p,hp,eq⟩ := attained s k
  obtain ⟨i,_,pos,fee⟩ := hp.1.offer univ hk le_rfl (by rw [card_univ,num]; omega)
  rw [card_univ,num] at pos fee
  rw [eq]
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have dp : (0:ℝ) < ((n-k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have bo := bill_nn hp.1.1 (shortName (exceptionMap σ))
  generalize shortName (exceptionMap σ) i = v at pos fee
  match v with
  | [] =>
    rw [go_nil,card_univ,num,tsub_self,zero_add,Nat.choose_eq_zero_of_lt
      (by omega : 1 < k)] at pos
    omega
  | [x] =>
    have card : (go (exceptionMap σ) univ [x]).card = 2 := by
      change (out _ _).card = 2
      rw [exception_range move,card_pair (move x)]
    rw [card,show n-2+1=n-1 by omega,one_exception_fraction hk kn] at fee
    simp only [List.length_cons,List.length_nil,zero_add,Nat.cast_one] at fee
    rw [div_mul_eq_mul_div,le_div_iff₀ np,one_mul] at fee
    exact min_le_of_right_le ((div_le_iff₀ dp).mpr (by rw [mul_comm]; exact fee))
  | x::y::v =>
    have nn := card_pos.mp (by rw [card_univ,num]; omega : 0 < (univ:Finset Q).card)
    have gp : 0 < (go (exceptionMap σ) univ (x::y::v)).card := card_pos.mpr (nn.image _)
    have ratio_le : (((n-(go (exceptionMap σ) univ (x::y::v)).card+1).choose k:ℕ):ℝ) /
        n.choose k ≤ 1 := by
      have den := Nat.choose_pos kn.le
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.choose_le_choose k (by omega)
    have two : (2:ℝ) ≤ (x::y::v).length := by exact_mod_cast (by simp : 2 ≤ (x::y::v).length)
    exact min_le_of_left_le ((two.trans fee).trans (mul_le_of_le_one_left bo ratio_le))

theorem exception_exact (move : ∀ x, σ x ≠ x) (num : Fintype.card Q = n)
    (hk : 2 ≤ k) (kn : k < n) :
    shortest (exceptionMap σ) = 2 ∧
      cost (exceptionMap σ) k = min 2 ((n:ℝ)/((n-k:ℕ):ℝ)) := by
  obtain ⟨s,eq⟩ := exception_short move num (by omega)
  have le := cost_le (s.feasible k)
  rw [eq,Nat.cast_ofNat] at le
  exact ⟨eq,(le_min le (exception_cover σ num hk kn)).antisymm (exception_lower move num hk kn)⟩

#print axioms exception_exact

end Limit
end Cerny195
