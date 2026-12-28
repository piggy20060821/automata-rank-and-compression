/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Regional192

/-!
# A power saving for arbitrary finite actions with suitable short experiments
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

open Light

def degree (q : ℕ) := (8*q)^(q+1)+1

def Price (q C b n l : ℕ) : Prop :=
  l ^ degree q ≤ (C*(4*b+3)) ^ degree q * n ^ (3 * degree q - 1)

/-- A crude cubic cost works on the initial finite range of orders. -/
theorem cubic (δ : A → Q → Q) (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧ w.length ≤ (Fintype.card Q)^3 := by
  obtain ⟨w,ok,len⟩ := small_end (δ:=δ) (s:=1) z []
    (by rw [one_mul]; exact card_le_univ _)
  exact ⟨w,ok,by simpa using len⟩

/-- A strict power saving for all choices of the number b of letters allowed
in the underlying linear-cost experiment. The constant depends only on q. -/
theorem regional_power (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (b : ℕ), Regional δ q b →
      ∀ z, ∃ w, (out δ w).card ≤ (out δ z).card ∧
        Price q C b (Fintype.card Q) w.length := by
  obtain ⟨base,supply⟩ := parameters hq
  refine ⟨base+2,?_⟩
  intro Q A _ _ δ b regionalWitness z
  let n := Fintype.card Q
  have pd : 1 ≤ degree q := Nat.succ_pos _
  rcases le_or_gt n base with small|large
  · obtain ⟨w,ok,fee⟩ := cubic δ z
    refine ⟨w,ok,(power_small pd small fee).trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      ((Nat.le_add_right base 2).trans (Nat.le_mul_of_pos_right _ (by omega))) _)
  obtain ⟨t,s,tp,sp,height,bits,top⟩ := supply n large.le
  obtain ⟨w,ok,fee⟩ := regionalWitness.global_time hq tp sp height bits z
  refine ⟨w,ok,(power_large pd (Nat.zero_lt_of_lt large) top fee).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)

#print axioms regional_power

end Many

end Cerny192
