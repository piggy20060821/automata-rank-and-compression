/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoLoss169

/-!
# An integral obstruction from every cut of a returning word
-/

@[expose] public section

noncomputable section

namespace Cerny169

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny110 Cerny123 Cerny137 Cerny149
variable {f b f' b' : Q → ℝ} {γ ε ρ : ℝ}
    {I Z : Type*} [Fintype I] [Fintype Z] {π : I → ℝ} {σ : Z → ℝ}
    {W : I → List A} {V : Z → List A}
open Cerny155.Redirect Cerny156.Redirect Cerny156.Variable
open Cerny167
variable {z₀ : List A} {μ : ℝ}

omit [Fintype Q] in
theorem heavy_cells (k : ℕ) (inside : go δ R z₀ ⊆ X) :
    ∃ S ⊆ X, (k+1)*S.card ≤ (sources δ R z₀ S).card ∧
       R.card + k*S.card ≤ k*X.card + (sources δ R z₀ S).card := by
  let g := fun y ↦ (R.filter (fun x ↦ run δ z₀ x = y)).card
  have all : R.card = ∑ y ∈ X, g y :=
    card_eq_sum_card_fiberwise (f:=run δ z₀) (fun x h ↦ inside (mem_go.mpr ⟨x,h,rfl⟩))
  let S := X.filter fun y ↦ k+1 ≤ g y
  have sub : S ⊆ X := filter_subset ..
  have eq : (sources δ R z₀ S).card = ∑ y ∈ S, g y :=
    (sum_card_fiberwise_eq_card_filter R S (run δ z₀)).symm
  have lower := sum_le_sum (s:=S) (f:=fun _ ↦ k+1) (g:=g)
    (fun x h ↦ (mem_filter.mp h).2)
  have upper := sum_le_sum (s:=X \ S) (f:=g) (g:=fun _ ↦ k) (fun x h ↦ by
    obtain ⟨x₀,x₁⟩ := mem_sdiff.mp h
    exact Nat.le_of_not_lt (fun l ↦ x₁ (mem_filter.mpr ⟨x₀,l⟩)))
  rw [sum_const,smul_eq_mul,mul_comm] at lower
  rw [sum_const,smul_eq_mul,mul_comm] at upper
  refine ⟨S,sub,eq.symm ▸ lower,?_⟩
  have b := congrArg (fun i ↦ k*i) (card_sdiff_add_card_eq_card sub)
  simp only [Nat.mul_add] at b
  have a := sum_sdiff sub (f:=g)
  omega

omit [Fintype Q] in
theorem CutBound.integral (q₀ : CutBound δ R z₀ ρ ε)
    (inside : go δ R z₀ ⊆ X) (lo : (k:ℝ) ≤ ρ) (hi : ρ ≤ (k:ℝ)+1) :
    (R.card-(k:ℝ)*X.card)*(k+1-ρ) ≤ ε := by
  obtain ⟨S,_,a₀,b₀⟩ := heavy_cells k inside
  have a₁ : ((k:ℝ)+1)*S.card ≤ ((sources δ R z₀ S).card:ℝ) := by exact_mod_cast a₀
  have b₁ : (R.card:ℝ)+k*S.card ≤ (k:ℝ)*X.card+(sources δ R z₀ S).card := by
    exact_mod_cast b₀
  linarith only [q₀ S,mul_le_mul_of_nonneg_right a₁ (sub_nonneg.mpr lo),
    mul_le_mul_of_nonneg_right b₁ (sub_nonneg.mpr hi)]

#print axioms CutBound.integral

omit [Fintype Q] in
theorem CutBound.bill (q₀ : CutBound δ R z₀ ρ (e+γ+ρ*c))
    (inside : go δ R z₀ ⊆ X) (pr : 0 ≤ ρ) (pg : 0 ≤ γ)
    (m : 0 < X.card) (ap : 0 < a)
    (bal : ρ*X.card*a = (R.card:ℝ)*a+n) (pay : γ*a=1)
    (lo : R.card = k*X.card+i) (hi : (k+1)*X.card=R.card+j) :
    a*i*j ≤ a*X.card*e + X.card + (a*R.card+n)*c+n*i := by
  have m₀ : (0:ℝ) < X.card := by positivity
  have a₀ : (0:ℝ) < a := by positivity
  have l : (R.card:ℝ) = k*X.card+(i:ℝ) := by exact_mod_cast lo
  have h : ((k:ℝ)+1)*X.card = R.card+(j:ℝ) := by exact_mod_cast hi
  have kl : (k:ℝ) ≤ ρ := by
    apply le_of_mul_le_mul_right _ (mul_pos m₀ a₀)
    linarith only [bal,mul_le_mul_of_nonneg_right
      (show (k:ℝ)*X.card ≤ R.card by rw [l]; simp) a₀.le,
      show (0:ℝ) ≤ n by positivity]
  have w : (i:ℝ)*(k+1-ρ) ≤ e+γ+ρ*c := by
    by_cases kh : ρ ≤ (k:ℝ)+1
    · have z := q₀.integral inside kl kh
      rwa [l,add_sub_cancel_left] at z
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge kh))).trans
      (by positivity)
  have u : (a:ℝ)*i*j ≤ (a:ℝ)*X.card*e + X.card + (a*R.card+(n:ℝ))*c+n*i := by
    linarith only [mul_le_mul_of_nonneg_right w (mul_pos m₀ a₀).le,
      congrArg (fun x ↦ x*(i:ℝ)*a) h,congrArg (fun x ↦ x*(i:ℝ)) bal,
      congrArg (fun x ↦ x*(c:ℝ)) bal,congrArg (fun x ↦ x*(X.card:ℝ)) pay]
  exact_mod_cast u

end Cerny169
