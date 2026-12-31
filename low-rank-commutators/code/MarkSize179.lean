/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkMass179

/-!
# Upper bounds at every actual terminal and a lower bound at the empty input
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

variable {μ : Law A} {σ : ℝ}

theorem initial_abs (stay : go δ P w ⊆ P) :
    ∑ y ∈ P, |error δ w (ones P) y| ≤ 2*((P.card:ℝ)-(go δ P w).card) := by
  have point (y : Q) : |error δ w (ones P) y| ≤
      act δ w (ones P) y + 1 - 2 * ones (go δ P w) y := by
    have h := Cerny178.Physical.ones_move δ P w y
    have b : ones (go δ P w) y ≤ 1 := by rw [ones]; split <;> norm_num
    rw [error,abs_le]
    constructor <;> linarith only [h,b]
  have k := sum_le_sum (s:=P) fun y _ ↦ point y
  have h : sources δ P w P = P := filter_true_of_mem fun _ m ↦ stay (run_mem m ..)
  have b : ∑ y ∈ P, ones (go δ P w) y = ((go δ P w).card:ℝ) := by
    simp [ones,inter_eq_right.mpr stay]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,b,sum_const,nsmul_eq_mul,
    count_sources,h] at k
  linarith only [k]

theorem size_sum (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ) (w : List A) :
    ∑ y ∈ P, size δ P μ (w++p) y ≤ 2*γ*(cost μ+w.length+p.length) := by
  have pt (u : List A) :
      ∑ y ∈ P, |error δ (u++(w++p)) (ones P) y| ≤
      2*γ*(((u.length:ℝ)+w.length)+p.length) := by
    have stay : go δ P (u++(w++p)) ⊆ P := by
      rw [go_append,go_append,ph]
      exact go_sub ..
    have h := guard (u++(w++p))
    simp only [List.length_append,Nat.cast_add] at h
    linarith only [initial_abs stay,h]
  unfold size
  rw [← eval_sum μ P (fun y u ↦ |error δ (u++(w++p)) (ones P) y|)]
  have g := h.gen.mono (k:=fun u ↦ ∑ y ∈ P, |error δ (u++(w++p)) (ones P) y|)
    (l:=fun u ↦ 2*γ*(((u.length:ℝ)+w.length)+p.length)) pt
  rw [eval_mul,eval_add,eval_add,h.fixed,h.fixed] at g
  exact g

theorem total_upper (guard : Hard δ P γ) (ph : P = out δ p) (h : Prob μ)
    (sp : 0 < σ) (tp : 0 < τ) (w : List A) :
    total δ P μ (w++p) σ τ ≤
      10*(Fintype.card Q:ℝ)*γ*(cost μ+w.length+p.length) := by
  let v := w++p
  let n := (Fintype.card Q:ℝ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have fee (y : Q) :
      value δ P μ v y σ τ ≤ n*(4*size δ P μ v y + huber σ (error δ v (held δ P μ) y)) := by
    have p := costAt_size δ P h.gen v y tp excess excess_nn
      (fun t ↦ max_le (le_abs_self _) (abs_nonneg _))
    have q := costAt_size δ P h.gen v y tp lack lack_nn
      (fun t ↦ max_le (neg_le_abs _) (abs_nonneg _))
    have e := (huber_le sp _).trans (raw_abs δ P h v y)
    obtain ⟨lo,hi⟩ := misses_range δ P h v y
    have m := (show (misses δ P μ v y)^2 ≤ misses δ P μ v y by
      rw [sq]; exact mul_le_of_le_one_right lo hi).trans (miss_size δ P h v y)
    unfold value scalar
    unfold n at *
    linarith only [p,q,mul_le_mul_of_nonneg_left e nn,mul_le_mul_of_nonneg_left m nn]
  have low := Cerny178.Physical.down_loss δ P v sp (held_le δ P h.gen)
  rw [raw_mass δ P h] at low
  have rl : loss δ P σ (raw δ P μ) v ≤ ∑ y ∈ P, size δ P μ v y :=
    sum_le_sum fun y _ ↦ (huber_le sp _).trans (raw_abs δ P h v y)
  have cnt := sum_le_sum (s:=P) fun y _ ↦ fee y
  simp only [← mul_sum,sum_add_distrib] at cnt
  have hard := size_sum guard ph h w
  unfold loss at low rl
  unfold n v at *
  unfold total
  linarith only [cnt,mul_le_mul_of_nonneg_left low nn,mul_le_mul_of_nonneg_left rl nn,
    mul_le_mul_of_nonneg_left hard nn]

theorem total_lower (guard : Hard δ P γ) (h : Prob μ)
    (sp : 0 < σ) (tp : 0 < τ) (v : List A) :
    0 ≤ total δ P μ v σ τ + (Fintype.card Q:ℝ)*γ*cost μ := by
  have k := sum_nonneg (s:=P) fun y _ ↦ value_nn δ P h.gen v y sp tp
  rw [total]
  linarith only [k,mul_le_mul_of_nonneg_left (paid_mass guard h)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q))]

#print axioms total_upper
#print axioms total_lower

end Cerny179.Mark
