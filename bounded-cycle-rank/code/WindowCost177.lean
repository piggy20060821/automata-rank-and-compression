/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Weighted177

/-!
# Parameters that leave fewer exceptions than the gap in rank
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

variable {T J H d : ℝ}

theorem numbers (np : 0 < n)
    (tp : 0 < τ) (ap : 0 < T)
    (fixed : 8*a*(2+8*L*H) ≤ T)
    (j1 : 256*a*L ≤ τ*J)
    (j2 : J*d ≤ n^3) (dp : 0 ≤ d)
    (tau : 8*T ≤ τ*n) :
    ∃ ε k s : ℝ, 0 < ε ∧ ε ≤ τ ∧ n*ε^2 = 8*τ*T ∧
      0 < k ∧ 0 ≤ s ∧ 16*k ≤ s*τ ∧ 8*n*τ*k ≤ ε^2 ∧
        4*a*(2*(1/n)+4*(L/n^2)*(2*H*n)+2*s*(L/n^2)*d) ≤ n*k := by
  let k := T/n^2
  let s := 16*k/τ
  let ε := Real.sqrt (8*τ*T/n)
  have kp : 0 < k := by unfold k; positivity
  have ep : 0 < ε := by unfold ε; positivity
  have eq : ε^2 = 8*τ*T/n := Real.sq_sqrt (by positivity)
  have small : ε ≤ τ := by
    have h : ε^2 ≤ τ^2 := by
      rw [eq,div_le_iff₀ np]
      linarith only [mul_le_mul_of_nonneg_left tau tp.le]
    exact le_of_sq_le_sq h tp.le
  have h1 : 4*a*(2*(1/n)+4*(L/n^2)*(2*H*n)) ≤ n*k/2 := by
    unfold k
    field_simp
    linarith only [fixed]
  have h2 : 4*a*(2*s*(L/n^2)*d) ≤ n*k/2 := by
    unfold s
    field_simp
    linarith only [mul_le_mul_of_nonneg_right j1 dp,mul_le_mul_of_nonneg_left j2 tp.le]
  refine ⟨ε,k,s,ep,small,by rw [eq,mul_div_cancel₀ _ np.ne'],kp,
    by unfold s; positivity, (div_mul_cancel₀ _ tp.ne').ge,?_,?_⟩
  · rw [eq]
    unfold k
    field_simp
    exact le_rfl
  · linarith only [h1,h2]

/-- The two scales are fixed before choosing the size of the action. -/
theorem constants (a1 : 1 ≤ a) (lp : 0 < L) (hp : 0 < H) (bp : 0 < B) :
    ∃ (T τ : ℝ) (j : ℕ), 0 < T ∧ 0 < τ ∧ τ ≤ 1 ∧
      8*τ*T < B ∧ 8*a*(2+8*L*H) ≤ T ∧
      256*a*L ≤ τ*j ∧ 8*T ≤ τ*j := by
  let T := 8*a*(2+8*L*H)
  have ap : 0 < a := by linarith
  have p : 0 < T := by unfold T; positivity
  let τ := min 1 (B/(16*T))
  have t : 0 < τ := lt_min zero_lt_one (by positivity)
  obtain ⟨j,h⟩ := exists_nat_ge (max (256*a*L) (8*T) / τ)
  rw [div_le_iff₀ t,mul_comm (j:ℝ),max_le_iff] at h
  refine ⟨T,τ,j,p,t,min_le_left ..,?_,le_rfl,h⟩
  have a : τ*(16*T) ≤ B := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  linarith only [a,bp]

#print axioms numbers

end Quiet

end Cerny177
