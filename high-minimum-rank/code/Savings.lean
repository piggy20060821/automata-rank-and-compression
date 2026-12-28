/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PrefixBound

/-!
# Truncating the local charge at the ambient dimension
-/
@[expose] public section
noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C : Finset Q} {p z : List A} {k b : ℕ} {f : Q → ℚ}

theorem positive_cut (sc : TransitiveAction δ)
    (large : (out δ z).card < (out δ p).card) :
    0 < finrank ℚ (cuts δ (family δ z) p) := by
  obtain ⟨I, hi, x, hx, nx⟩ := difference sc large
  have ne : cut δ p I (out δ z) ≠ 0 := by
    intro eq
    have xval := congrFun eq x
    have mem := mem_symmDiff.mpr (Or.inl ⟨hx, nx⟩)
    simp [cut, mark_apply, mem] at xval
  have gt : ⊥ < cuts δ (family δ z) p := by
    refine lt_of_le_of_ne bot_le ?_
    intro e
    have h := cut_mem δ p hi (origin δ z)
    rw [← e, Submodule.mem_bot] at h
    exact ne h
  simpa only [finrank_bot] using Submodule.finrank_lt_finrank_of_lt gt

theorem capped_prefix (sc : TransitiveAction δ) (e : ExactOne (family δ z) C)
    (h : Reads δ C b f) (large : (out δ z).card < (out δ p).card) :
    ∃ u : List A, u.length ≤ min (2*(Fintype.card Q - (out δ p).card))
      (Fintype.card Q - 1) + max b 1 ∧
      (out δ (p ++ u)).card < (out δ p).card := by
  apply fee_word
  apply not_holds (closed δ z) e h (escapes sc e h large)
  have one := positive_cut sc large
  have dim := Submodule.finrank_le (cuts δ (family δ z) [])
  rw [finrank_pi] at dim
  have gap := budget δ (family δ z) p
  omega

/-- Natural division gives the floor in the closed form of the saving. -/
def saving (n k : ℕ) : ℕ := (2*k - n)^2 / 4

theorem next_saving (n k : ℕ) : saving n (k+1) = saving n k + (2*k+1-n) := by
  unfold saving
  by_cases cut : n ≤ 2*k
  · have expand : (2*(k+1) - n)^2 = (2*k-n)^2 + 4*(2*k+1-n) := by
      rw [show 2*(k+1)-n = (2*k-n)+2 by omega, show 2*k+1-n = (2*k-n)+1 by omega]
      ring
    rw [expand]
    omega
  · have : 2*(k+1)-n = 0 ∨ 2*(k+1)-n = 1 := by omega
    rw [show 2*k-n = 0 by omega, show 2*k+1-n = 0 by omega]
    rcases this with eq | eq <;> rw [eq] <;> decide

theorem capped_total (sc : TransitiveAction δ) (e : ExactOne (family δ z) C)
    (h : Reads δ C b f) (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧
      w.length + saving (Fintype.card Q) k ≤ k^2 + k*(b-1) := by
  induction k with
  | zero => exact ⟨[],Nat.zero_le _,by simp [saving]⟩
  | succ k ih =>
    obtain ⟨p, drop, cost⟩ := ih (by omega)
    have ar : (k+1)^2 + (k+1)*(b-1) = k^2 + k*(b-1) + 2*k + max b 1 := by
      simp only [sq,add_mul,mul_add,mul_one,one_mul]
      omega
    have pos : 0 < Fintype.card Q := by omega
    rw [ar, next_saving]
    by_cases skip : k+1 ≤ Fintype.card Q - (out δ p).card
    · exact ⟨p,skip,by omega⟩
    have sm : (out δ z).card < (out δ p).card := by omega
    obtain ⟨u, length, lower⟩ := capped_prefix sc e h sm
    have small := card_le_univ (out δ p)
    refine ⟨p ++ u,by omega,?_⟩
    rw [List.length_append]
    omega

theorem capped_square (sc : TransitiveAction δ) (least : Least δ z)
    (e : ExactOne (family δ z) C) (h : Reads δ C b f)
    (condition : 4*((Fintype.card Q - (out δ z).card)*(b-1)) ≤
      (2*(Fintype.card Q - (out δ z).card)-Fintype.card Q)^2) :
    ∃ w : List A, (out δ w).card = (out δ z).card ∧
      w.length ≤ (Fintype.card Q - (out δ z).card)^2 := by
  obtain ⟨w,drop,cost⟩ := capped_total sc e h le_rfl
  have lo := least w
  have hi := card_le_univ (out δ w)
  unfold saving at cost
  exact ⟨w,by omega,by omega⟩

end Cerny175
