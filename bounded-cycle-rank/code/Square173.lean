/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Round173

/-!
# A quadratic transfer inequality without logarithms
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

theorem tick_pay (B d : ℕ) (G : ℝ) :
    ((d:ℝ)+1) * tick B G d ≤ G := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < d+1)).mp (min_le_right _ _)

theorem bill_trivial (B d : ℕ) (G : ℝ) : bill B G d ≤ (d:ℝ) * B := by
  calc
    _ ≤ ∑ _i ∈ range d, (B:ℝ) := sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem bill_square (B d : ℕ) (hg : 0 ≤ G) :
    (bill B G d)^2 ≤ 2 * B * G * (d:ℝ) := by
  induction d with
  | zero => simp [bill]
  | succ d ih =>
    have hn : 0 ≤ tick B G d := by unfold tick; positivity
    have h₁ := mul_le_mul_of_nonneg_right (bill_trivial B d G) hn
    have h₂ := mul_le_mul_of_nonneg_right
      (show tick B G d ≤ B from min_le_left _ _) hn
    have h₃ := mul_le_mul_of_nonneg_left (tick_pay B d G) (Nat.cast_nonneg (α := ℝ) B)
    have h₄ : bill B G (d+1) = bill B G d + tick B G d := sum_range_succ _ _
    rw [h₄,Nat.cast_succ]
    linarith only [ih,h₁,h₂,h₃,sq_nonneg (tick B G d)]

theorem pairs_bound (n : ℕ) :
    2 * (pairs n : ℝ) ≤ (n:ℝ)^2 := by
  have h : 2 * pairs n ≤ n^2 := by
    unfold pairs
    rw [pow_two]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le _ _))
  exact_mod_cast h

theorem transfer (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) :
    ∃ w, #(out δ w) = #(out δ v) ∧
        (w.length : ℝ)^2 ≤ (Fintype.card Q : ℝ)^3 * G := by
  have hg := upper_nonneg hu hv ((Nat.cast_nonneg _).trans hc)
  obtain ⟨w,hw,h⟩ := round_full hu hv hc
  refine ⟨w,hw,?_⟩
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2)
  refine (bill_square _ _ hg).trans ?_
  have hd : ((Fintype.card Q - #(out δ v) : ℕ):ℝ) ≤ Fintype.card Q :=
    Nat.cast_le.mpr (Nat.sub_le _ _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (pairs_bound _) hg)
    hd (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Cerny173
