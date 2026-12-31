/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Window173

/-!
# Doubled time budgets and a doubly exponential error estimate
-/

@[expose] public section

noncomputable section

namespace Cerny173.Scale

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {R X : Finset Q} {p z : List A} {n k L e c U V W T d a : ℕ}
    {ρ γ : ℝ}

/-- One stage consists of an early word, a mixing comparison, and a second
copy of that same word. -/
def ramp (n a : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => 2*ramp n a i + 2*n^2

theorem ramp_mono (n a : ℕ) : Monotone (ramp n a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [ramp]
  omega

theorem ramp_length (n a i : ℕ) :
    ramp n a i + 2*n^2 = 2^i * (a+2*n^2) := by
  induction i with
  | zero => simp [ramp]
  | succ i ih => rw [ramp,pow_succ' 2 i,Nat.mul_assoc,← ih]; omega

private def tailErr (i : ℕ) : ℝ := 1 / (2 * 2^(2^i:ℕ))

private theorem err_next (i : ℕ) : tailErr (i+1) = 2*tailErr i ^ 2 := by
  unfold tailErr
  rw [pow_succ 2 i,pow_mul]
  ring

private theorem err_limit (h : n ≤ 2^(2^k:ℕ)) :
    2*tailErr k*n ≤ 1 := by
  have hr : (n:ℝ) ≤ 2^(2^k:ℕ) := by exact_mod_cast h
  unfold tailErr
  field_simp
  exact hr

private theorem iterate {x : ℕ → ℝ} {b : ℝ}
    (b0 : 0 ≤ b) (b1 : b ≤ 1/100) (small : x 0 + b ≤ 1/100)
    (pos : ∀ i, i < k → 0 ≤ x i)
    (step : ∀ i, i < k → x (i+1) ≤ b+(x i + b)^2) :
    x k + b ≤ 4*b + tailErr k := by
  induction k with
  | zero =>
    have t : tailErr 0 = 1/4 := by norm_num [tailErr]
    linarith
  | succ i ih =>
    have h := ih (fun j hj ↦ pos j (by omega)) (fun j hj ↦ step j (by omega))
    have s := step i (by omega)
    have nn := pos i (by omega)
    have c := pow_le_pow_left₀ (show 0 ≤ x i+b by linarith) h 2
    rw [err_next]
    nlinarith only [s,c,sq_nonneg (4*b-tailErr i),
      mul_le_mul_of_nonneg_left b1 b0]

private theorem last_step {b x y : ℝ} (b0 : 0 ≤ b) (x0 : 0 ≤ x)
    (lim : n ≤ 2^(2^k:ℕ)) (bound : x+b ≤ 4*b+tailErr k)
    (step : y ≤ b+(x+b)^2)
    (ib : 0 < b → 1 ≤ (n:ℝ)*b) (iy : 0 < y → 1 ≤ (n:ℝ)*y) :
    y ≤ b + 34*b^2 := by
  have ne : 0 ≤ tailErr k := by unfold tailErr; positivity
  have t₀ : 2*tailErr k*(n:ℝ) ≤ 1 := err_limit lim
  have t₁ : tailErr k ≤ 1 := by
    unfold tailErr
    rw [div_le_iff₀ (by positivity)]
    have h : (1:ℝ) ≤ 2^(2^k:ℕ) := one_le_pow₀ (by norm_num)
    linarith
  by_cases h : 0 < b
  · have i := ib h
    have pn : 0 < (n:ℝ) := by
      by_contra! z
      linarith only [i,mul_nonpos_of_nonpos_of_nonneg z b0]
    have bb : tailErr k ≤ b := by
      apply le_of_mul_le_mul_right _ pn
      linarith
    have v := pow_le_pow_left₀ (add_nonneg x0 b0)
      (show x+b ≤ 5*b by linarith) 2
    nlinarith only [step,v,sq_nonneg b]
  have bz : b = 0 := le_antisymm (le_of_not_gt h) b0
  subst b
  norm_num at step bound ⊢
  by_contra! bad
  have i := iy bad
  have s : y ≤ tailErr k := step.trans ((pow_le_pow_left₀ x0 bound 2).trans
    (by nlinarith only [ne,t₁]))
  linarith only [i,t₀,mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ n by positivity)]

variable {B : ℕ}

theorem improve [Nonempty Q] (sc : TransitiveAction δ)
    (nq : n = Fintype.card Q) (lim : n ≤ 2^(2^k:ℕ))
    (narrow : 300*(best δ a - best δ B) ≤ best δ B)
    (hu : ramp n a (k+1) ≤ U) (uv : U ≤ V)
    (wind : 2*V + 3*U + 2*n^2 ≤ W) (wb : W ≤ B) :
    gap δ B U V ≤ gap δ B V W + 34*gap δ B V W ^ 2 := by
  subst n
  let n := Fintype.card Q
  let b := gap δ B V W
  let x := fun i ↦ gap δ B (ramp n a i) V
  have wi : V ≤ W := by omega
  have early (i : ℕ) (hi : i ≤ k+1) : ramp n a i ≤ U :=
    (ramp_mono n a hi).trans hu
  have av : a ≤ V := (early 0 (Nat.zero_le _)).trans uv
  have low (i : ℕ) (hi : i ≤ k+1) : 0 ≤ x i :=
    gap_nn δ B ((early i hi).trans uv)
  have step (i : ℕ) (hi : i ≤ k) : x (i+1) ≤ b+(x i+b)^2 := by
    unfold x b
    rw [gap_add]
    have h := early i (by omega)
    exact gap_step sc (ramp_mono n a (Nat.le_succ _))
      ((early (i+1) (by omega)).trans uv) wi wb le_rfl (by omega)
  have b0 : 0 ≤ b := gap_nn δ B wi
  have b1 : b ≤ 1/100 := gap_small δ av wb narrow
  have st : x 0+b ≤ 1/100 := by
    unfold x b
    rw [gap_add]
    exact gap_small δ le_rfl wb narrow
  have bound : x k + b ≤ 4*b + tailErr k :=
    iterate b0 b1 st (fun i hi ↦ low i (by omega)) (fun i hi ↦ step i (by omega))
  have near : gap δ B U V ≤ x (k+1) := by
    have z := gap_nn δ B hu
    have e := gap_add δ B (ramp n a (k+1)) U V
    unfold x
    linarith only [z,e]
  exact near.trans (last_step b0 (low k (by omega)) lim bound (step k le_rfl)
    (fun h ↦ gap_unit δ h) (fun h ↦ gap_unit δ h))

#print axioms improve

end Cerny173.Scale
