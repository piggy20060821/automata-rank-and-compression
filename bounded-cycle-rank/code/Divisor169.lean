/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Integral169

/-!
# A finite rank divisibility test with priced returns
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

theorem factor_cost [Nonempty Q] (sc : TransitiveAction δ)
    (ap : 0 < a) (m : 0 < X.card)
    (z : TwoLoss δ R X v z₀ L e c)
    (lim : 2*a*R.card*(Fintype.card Q-1) ≤ L) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ*X.card*a = (R.card:ℝ)*a+Fintype.card Q ∧
       CutBound δ R z₀ ρ (e+1/(a:ℝ)+ρ*c) := by
  let n := Fintype.card Q
  let ρ := ((R.card:ℝ)*a+n)/((X.card:ℝ)*a)
  have pr : 0 ≤ ρ := by unfold ρ; positivity
  have ap' : (0:ℝ) < a := by positivity
  have bal : ρ*X.card*a = (R.card:ℝ)*a+n := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  refine ⟨ρ,pr,bal,z.control sc lim (by positivity) pr ?_ ?_⟩
  · apply le_of_mul_le_mul_right _ ap'
    rw [mul_assoc,one_div,inv_mul_cancel₀ ap'.ne']
    unfold n at bal
    linarith
  · push_cast
    apply le_of_mul_le_mul_right _ ap'
    field_simp
    nlinarith

/-- The two nonnegative integers i and j are the distances to adjacent
multiples of |X|. No sparsity, permutation or synchronizability hypothesis. -/
theorem divisibility [Nonempty Q] (sc : TransitiveAction δ)
    (ap : 0 < a) (m : 0 < X.card) (inside : go δ R z₀ ⊆ X)
    (z : TwoLoss δ R X v z₀ L e c)
    (lim : 2*a*R.card*(Fintype.card Q-1) ≤ L)
    (lo : R.card = k*X.card+i) (hi : (k+1)*X.card=R.card+j) :
    a*i*j ≤ a*X.card*e + X.card + (a*R.card+Fintype.card Q)*c+Fintype.card Q*i := by
  obtain ⟨ρ,pr,bal,q⟩ := factor_cost sc ap m z lim
  exact q.bill inside pr (by positivity) m ap bal
    (by rw [one_div,inv_mul_cancel₀ (by positivity : (a:ℝ) ≠ 0)]) lo hi

#print axioms divisibility

end Cerny169
