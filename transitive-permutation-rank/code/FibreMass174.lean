/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Marginals174

/-!
# A weighted absolute deviation bound for all physical fibres
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

omit [Fintype Q] [DecidableEq Q] in
private theorem abs_total {f : Q → ℝ} (cuts : ∀ S ⊆ R, ∑ x ∈ S, f x ≤ ε)
    (zero : ∑ x ∈ R, f x = 0) :
    ∑ x ∈ R, |f x| ≤ 2*ε := by
  have h (x : Q) : |f x| = 2*max 0 (f x) - f x := by
    rcases le_total 0 (f x) with l|l
    · rw [abs_of_nonneg l,max_eq_right l]
      ring
    rw [abs_of_nonpos l,max_eq_left l]
    ring
  simp only [h,sum_sub_distrib,← mul_sum,zero,sub_zero]
  exact mul_le_mul_of_nonneg_left (pos_total cuts) (by norm_num)

/-- All points of the target are counted, including the empty cells. -/
def fibre (δ : A → Q → Q) (P : Finset Q) (v : List A) (x : Q) : ℕ :=
  (P.filter fun y ↦ run δ v y = x).card

omit [Fintype Q] in
theorem fibre_sum (δ : A → Q → Q) (P S : Finset Q) (v : List A) :
    ∑ x ∈ S, (fibre δ P v x : ℝ) = (sources δ P v S).card := by
  rw [← Nat.cast_sum]
  exact congrArg _ (sum_card_fiberwise_eq_card_filter P S (run δ v))

/-- Equation (16), without a floor/ceiling choice for the quotient. -/
theorem Blend.fibres (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ w : List A, w.length ≤ L → P.card ≤ (go δ P (w++p)).card + e)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (v : List A) (inside : go δ P v ⊆ X)
    (bal : (P.card : ℝ) = ρ*X.card) :
    ∑ x ∈ X, |(fibre δ P v x : ℝ) - ρ| ≤
      2 * (e + ε + ρ * (γ * ((L : ℝ) + p.length + v.length))) := by
  apply abs_total (f := fun x ↦ (fibre δ P v x : ℝ) - ρ)
  · intro S _
    have q := b.transport keep hard pos v S
    have bound := sum_le_sum (s := S) (g := fun _ ↦ (1 : ℝ))
      (f := hit π (fun i ↦ go δ X ((W i ++ p) ++ v))) (fun x _ ↦ hit_le_one b.law _ x)
    rw [sum_const,nsmul_eq_mul,mul_one] at bound
    rw [sum_sub_distrib,fibre_sum,sum_const,nsmul_eq_mul]
    linarith only [q,mul_le_mul_of_nonneg_left bound b.pos]
  have eq : sources δ P v X = P :=
    filter_true_of_mem (fun x hx ↦ inside (run_mem hx ..))
  rw [sum_sub_distrib,fibre_sum,eq,sum_const,nsmul_eq_mul,bal,mul_comm,sub_self]

private theorem nearest_nat (j : ℕ) (low : (k:ℝ)-1/2 ≤ ρ) (high : ρ ≤ (k:ℝ)+1/2) :
    |(k:ℝ)-ρ| ≤ |(j:ℝ)-ρ| := by
  rcases lt_trichotomy j k with h|h|h
  · have le : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    rw [abs_le]
    constructor <;> linarith only [le,low,high,neg_le_abs ((j:ℝ)-ρ)]
  · rw [h]
  have le : (k:ℝ)+1 ≤ j := by exact_mod_cast h
  rw [abs_le]
  constructor <;> linarith only [le,low,high,le_abs_self ((j:ℝ)-ρ)]

omit [Fintype Q] [DecidableEq Q] in
theorem ratio_bound {g : Q → ℕ} (dev : ∑ x ∈ X, |(g x : ℝ) - ρ| ≤ ε)
    (low : (k:ℝ)-1/2 ≤ ρ) (high : ρ ≤ (k:ℝ)+1/2) :
    X.card * |(k:ℝ)-ρ| ≤ ε := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun x _ ↦ nearest_nat (g x) low high)).trans dev

#print axioms Blend.fibres
#print axioms ratio_bound

end Cerny174.Events
