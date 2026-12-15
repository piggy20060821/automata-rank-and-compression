/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Records117
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Uniform finite colourings by reindexing finite sums
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

/-- Swapping one coordinate with a free colour is a bijection. -/
def recolour (Q : Type*) [DecidableEq Q] (d : ℕ) (x : Q) :
    ((Q → Fin d) × Fin d) ≃ ((Q → Fin d) × Fin d) where
  toFun p := (Function.update p.1 x p.2,p.1 x)
  invFun p := (Function.update p.1 x p.2,p.1 x)
  left_inv p := by simp
  right_inv p := by simp

def hit (f : Q → Fin d) (x y : Q) : ℕ := if f x = f y then 1 else 0

theorem hit_count (d : ℕ) (diff : y ≠ x) :
    d * (∑ f : Q → Fin d, hit f x y) = Fintype.card (Q → Fin d) := by
  have c := Fintype.sum_equiv (recolour Q d y)
    (fun p ↦ hit p.1 x y) (fun p ↦ if p.1 x = p.2 then (1:ℕ) else 0)
    (by intro p; simp [recolour,hit,Function.update_of_ne (Ne.symm diff)])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at c
  simpa [← mul_sum] using c

theorem hit_le (d : ℕ) (x y : Q) :
    d * (∑ f : Q → Fin d, hit f x y) ≤
      Fintype.card (Q → Fin d) * (1 + if y=x then d else 0) := by
  by_cases eq : y=x
  · rw [eq]
    simp [hit,mul_add]
    rw [mul_comm d]
    omega
  simp [hit_count d eq,eq]

/-- A selection bound useful both for choosing endpoint colours and for
choosing representative colours. -/
theorem choose_half {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (I : Finset ℕ) (w : Ω → ℕ → ℕ) (d k : ℕ)
    (avg : ∀ i ∈ I, d*(∑ f, w f i) ≤ Fintype.card Ω*k) :
    ∃ f : Ω, ∃ J ⊆ I, I.card ≤ 2*J.card ∧ ∀ i ∈ J, d*w f i ≤ 2*k := by
  have c : (∑ f, ∑ i ∈ I, d*w f i) ≤ ∑ _ : Ω, I.card*k := by
    rw [sum_comm]
    apply le_trans (b:= ∑ _ ∈ I, Fintype.card Ω*k)
    · apply sum_le_sum
      intro i mi
      rw [← mul_sum]
      exact avg i mi
    simp [mul_left_comm]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty c
  let J := I.filter fun i ↦ d*w f i ≤ 2*k
  refine ⟨f,J,filter_subset ..,?_,fun _ m ↦ (mem_filter.mp m).2⟩
  have high : (I \ J).card * (2*k+1) ≤ ∑ i ∈ I, d*w f i := by
    apply le_trans (b:=∑ _ ∈ I \ J, (2*k+1))
    · simp
    apply le_trans _ (sum_le_sum_of_subset (show I \ J ⊆ I from sdiff_subset))
    apply sum_le_sum
    intro i mi
    obtain ⟨m,n⟩ := mem_sdiff.mp mi
    exact Nat.lt_of_not_ge (fun a ↦ n (mem_filter.mpr ⟨m,a⟩))
  have tot : (I \ J).card + J.card = I.card := card_sdiff_add_card_eq_card (filter_subset ..)
  by_contra bad
  have t := Nat.mul_le_mul_right k (show I.card ≤ 2*(I\J).card by omega)
  nlinarith

end Cerny117
