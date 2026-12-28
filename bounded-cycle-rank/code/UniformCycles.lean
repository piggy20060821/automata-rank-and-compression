/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Reset192

/-!
# Uniform little-oh for any fixed bounds on witness length and number of cycles
-/
@[expose] public section

noncomputable section
namespace Cerny192.Many
open Cerny104 Cerny105 Cerny191.Two
open scoped Classical
universe u v

theorem uniform_cycles (q L b : ℕ) (hq : 1 ≤ q) :
    ∃ N : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (a : List A), N ≤ Fintype.card Q → a.length ≤ L →
      (circuits (run δ a)).card ≤ q →
        ∃ w, (∀ u, (out δ w).card ≤ (out δ u).card) ∧ b*w.length ≤ (Fintype.card Q)^3 := by
  obtain ⟨C, bound⟩ := few_cycle_minimum.{u,v} q hq
  let D := degree q
  have pd : 0 < D := Nat.succ_pos _
  refine ⟨b^D*(C*(4*L+3))^D,?_⟩
  intro Q A inst dec δ a large len cyc
  obtain ⟨w, best, price⟩ := bound δ a cyc
  let n := Fintype.card Q
  refine ⟨w,best,?_⟩
  have h : b^D*(C*(4*a.length+3))^D ≤ n := by
    apply le_trans _ large
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
  have short : (b*w.length)^D ≤ (n^3)^D := by
    calc
      _ = b^D*w.length^D := mul_pow _ _ _
      _ ≤ b^D*((C*(4*a.length+3))^D*n^(3*D-1)) := Nat.mul_le_mul_left _ price
      _ = (b^D*(C*(4*a.length+3))^D)*n^(3*D-1) := (Nat.mul_assoc ..).symm
      _ ≤ n*n^(3*D-1) := Nat.mul_le_mul_right _ h
      _ = n^(3*D) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3*D)]
      _ = _ := pow_mul n 3 D
  by_contra! too_long
  exact short.not_gt (Nat.pow_lt_pow_left too_long pd.ne')

end Cerny192.Many
