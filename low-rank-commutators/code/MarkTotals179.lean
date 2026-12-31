/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkScale179

/-!
# Closing the numerical budget for exceptions and physical time
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {T σ F J N C : ℝ}

theorem Threshold.expense (h : Threshold M F B T τ ρ ε J)
    (z : Setup M F B T σ τ ρ ε) (bp : 0 < B) (np : 0 < N)
    (dp : 0 ≤ d) (price : J*d ≤ 2*N^3) :
    22*(M/N^2)*d*(T/N) + 162*N*(M/N^2)*(F*N)*ε ≤ (B*N/2)*(ε*(T/N)) := by
  have ep := z.ep
  have tp := z.tp
  have near : 176*M*d ≤ 2*N^3*ε*B := by
    linarith only [mul_le_mul_of_nonneg_right h.base dp,
      mul_le_mul_of_nonneg_right price (mul_pos ep bp).le]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right near tp.le,
    mul_le_mul_of_nonneg_right z.danger (show 0 ≤ N^3*ε by positivity)]

theorem Threshold.clock (h : Threshold M F B T τ ρ ε J)
    (np : 0 < N) (price : J*d ≤ 2*N^3)
    (pd : L ≤ d) (wd : C ≤ 2*d+L) (cg : k ≤ d) :
    k+(C+L) ≤ B*N^3 := by
  have jp := zero_lt_one.trans_le h.unit
  apply le_of_mul_le_mul_left _ jp
  linarith only [price,mul_le_mul_of_nonneg_left pd jp.le,
    mul_le_mul_of_nonneg_left cg jp.le,mul_le_mul_of_nonneg_left wd jp.le,
    mul_le_mul_of_nonneg_right h.time (show 0 ≤ N^3 by positivity)]

theorem Setup.narrow (h : Setup M F B T σ τ ρ ε) (bp : 0 < B)
    (lim : C ≤ 2/B) : 2*ρ*C+2*ε ≤ B := by
  have k := mul_le_mul_of_nonneg_left ((le_div_iff₀ bp).mp lim) h.rp.le
  apply le_of_mul_le_mul_left _ bp
  linarith only [h.wide,k,mul_le_mul_of_nonneg_left h.eps bp.le]

theorem few_wide (δ : A → Q → Q) (v : List A) (P : Finset Q) (bp : 0 < B) :
    ((P.filter (fun y ↦ (2:ℝ)/B < (fibre δ v y).card)).card:ℝ) ≤
      B*(Fintype.card Q:ℝ)/2 := by
  let W := P.filter (fun y ↦ (2:ℝ)/B < (fibre δ v y).card)
  have sum : ∑ y ∈ W, ((fibre δ v y).card:ℝ) ≤ (Fintype.card Q:ℝ) := by
    have c := count_sources δ univ W v
    have l : ((sources δ univ v W).card:ℝ) ≤ (Fintype.card Q:ℝ) :=
      Nat.cast_le.mpr (card_le_univ _)
    have each (y : Q) : act δ v (ones univ) y = ((fibre δ v y).card:ℝ) := by
      rw [on_fibre]
      simp [ones]
    simp only [each] at c
    exact c.le.trans l
  have m := sum_le_sum (s:=W) fun y h ↦
    (show (2:ℝ)/B < ((fibre δ v y).card:ℝ) from (mem_filter.mp h).2).le
  rw [sum_const,nsmul_eq_mul] at m
  have l := m.trans sum
  rw [← mul_div_assoc,div_le_iff₀ bp] at l
  change (W.card:ℝ) ≤ _
  linarith only [l]

#print axioms Threshold.expense
#print axioms few_wide

end Cerny179.Mark
