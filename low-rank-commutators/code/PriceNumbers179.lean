/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AllCosts179
public import WindowCost177

/-!
# A quadratic time horizon with square-root accuracy down to one letter
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Priced

variable {J d : ℝ}

/-- Here M determines how far out the exceptional set can be trimmed.
It is independent of both τ and the order. -/
theorem parameters (np : 0 < n) (tp : 0 < τ) (mp : 0 < M)
    (fixed : 8*a*(2+4*L) ≤ M) (j1 : 256*a*L ≤ τ*J)
    (j2 : J*d ≤ n^3) (dp : 0 ≤ d) :
    ∃ ε k s : ℝ, 0 < ε ∧ ε^2*(τ/(8*M)*n^2) ≤ τ^2 ∧ n^2*ε^2 = 8*τ*M ∧
      0 < k ∧ 0 ≤ s ∧ 16*k ≤ s*τ ∧ 8*n*τ*k ≤ ε^2 ∧
        4*a*(2*(1/n^2)+4*(L/n^2)+2*s*(L/n^2)*d) ≤ n*k := by
  let k := M/n^3
  let s := 16*k/τ
  let ε := Real.sqrt (8*τ*M/n^2)
  have kp : 0 < k := by unfold k; positivity
  have ep : 0 < ε := by unfold ε; positivity
  have eq : ε^2 = 8*τ*M/n^2 := Real.sq_sqrt (by positivity)
  have small : ε^2*(τ/(8*M)*n^2) = τ^2 := by
    rw [eq]
    field_simp
  have h1 : 4*a*(2*(1/n^2)+4*(L/n^2)) ≤ n*k/2 := by
    unfold k
    field_simp
    linarith only [fixed]
  have h2 : 4*a*(2*s*(L/n^2)*d) ≤ n*k/2 := by
    unfold s
    field_simp
    linarith only [mul_le_mul_of_nonneg_right j1 dp,mul_le_mul_of_nonneg_left j2 tp.le]
  refine ⟨ε,k,s,ep,small.le,by rw [eq,mul_div_cancel₀ _ (by positivity)],kp,
    by unfold s; positivity,(div_mul_cancel₀ _ tp.ne').ge,?_,?_⟩
  · rw [eq]
    unfold k
    field_simp
    exact le_rfl
  · linarith only [h1,h2]

#print axioms parameters

end Priced

end Cerny179
