/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Threshold193

/-!
# From the integer power bound to a uniform subcubic estimate

The transitivity assumption here is stated using only the individual bijective
letters. The cutoff depends on the desired saving, not on the input alphabet.
-/
@[expose] public section
noncomputable section

namespace Cerny193.Activity
open Cerny104 Cerny105 Cerny150
open scoped Classical
universe u v

variable {Q : Type u} {A : Type v} {δ : A → Q → Q}

def TransitiveLetters (δ : A → Q → Q) : Prop :=
  ∀ x y, ∃ w : List A, (∀ a ∈ w, Function.Bijective (δ a)) ∧ run δ w x = y

theorem perm_run (w : List A) (all : ∀ a ∈ w, Function.Bijective (δ a)) :
    Function.Injective (run δ w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih =>
    exact (ih (fun b m => all b (List.mem_cons_of_mem _ m))).comp
      (all a List.mem_cons_self).1

theorem to_ST (h : TransitiveLetters δ) : ST δ := by
  intro x y
  obtain ⟨w,b,e⟩ := h x y
  exact ⟨w,perm_run w b,e⟩

theorem dyadic_fifth (t : ℕ) (h : 32 ≤ t) : t^5 ≤ 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have a := Nat.pow_le_pow_left (show 10*(t+1) ≤ 11*t by omega) 5
    have b := Nat.mul_le_mul_right (t^5) (show 11^5 ≤ 2*10^5 by decide)
    rw [mul_pow,mul_pow] at a
    have c : (t+1)^5 ≤ 2*t^5 := by omega
    rw [pow_succ 2 t]
    omega

theorem log_cost (M n : ℕ) (big : 2^(32+16*M) ≤ n) :
    M*(Nat.log 2 n+1)^4 ≤ n := by
  let t := Nat.log 2 n
  have ht : 32+16*M ≤ t := Nat.le_log_of_pow_le (by decide) big
  change M*(t+1)^4 ≤ n
  calc
    _ ≤ M*(2*t)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 16*M*t^4 := by ring
    _ ≤ t*t^4 := Nat.mul_le_mul_right _ (by omega)
    _ = t^5 := by ring
    _ ≤ 2^t := dyadic_fifth _ (by omega)
    _ ≤ n := Nat.pow_log_le_self _ (by exact ne_of_gt (lt_of_lt_of_le (by positivity) big))

/-- Uniform little-oh, in integer form. For every requested integer factor b
the same cutoff works across the whole class. -/
theorem uniform_subcubic (b : ℕ) :
    ∃ N : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → TransitiveLetters δ →
        ∃ w, (∀ u, (out δ w).card ≤ (out δ u).card) ∧ b*w.length ≤ (Fintype.card Q)^3 := by
  let M := b^14*64*40990^14
  refine ⟨2^(32+16*M), ?_⟩
  intro Q A inst dec δ big h
  let n := Fintype.card Q
  let d := Nat.log 2 n + 1
  obtain ⟨w,best,cost⟩ := transitive_minimum (to_ST h)
  refine ⟨w,best,?_⟩
  have short : (b*w.length)^14 ≤ (n^3)^14 := by
    calc
      _ = b^14*w.length^14 := mul_pow _ _ _
      _ ≤ b^14*(64*40990^14*n^41*d^4) := Nat.mul_le_mul_left _ cost
      _ = n^41*(M*d^4) := by unfold M; ring
      _ ≤ n^41*n := Nat.mul_le_mul_left _ (log_cost M n big)
      _ = _ := by ring
  by_contra! hlt
  exact short.not_gt (Nat.pow_lt_pow_left hlt (by decide))

end Cerny193.Activity
