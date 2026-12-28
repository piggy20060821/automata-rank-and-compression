/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Contrast124

/-!
# A finite mass test implies a bound on the total rank price
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

def Exposes (δ : A → Q → Q) (K : ℕ) : Prop :=
  ∀ f : Q → ℝ, 0 ≤ f → ∀ h : ℝ, 0 < h → h ≤ 1 → mass f = h * Fintype.card Q →
    ∃ S, Varies δ f S h ∧ (∑ w ∈ S, List.length w) ≤ K

variable {K : ℕ}

theorem cap_mass (P : Peak δ k c f t) (c0 : 0 < c) : mass f ≤ Fintype.card Q := by
  let g : Q → ℝ := fun x ↦ min (f x) 1
  have q : mass g ≤ Fintype.card Q := by
    calc
      _ ≤ ∑ _x : Q, (1 : ℝ) := sum_le_sum fun x _ ↦ min_le_right _ _
      _ = _ := by simp
  obtain ⟨w,d⟩ := P.high g (fun x ↦ le_min (P.nn x) zero_le_one)
  have u := P.low w
  have a : score δ k 0 f w ≤ score δ k 0 g w := clip δ k le_rfl P.nn w
  unfold score at a u d
  apply le_trans _ q
  exact le_of_mul_le_mul_left (by linarith : c*mass f ≤ c*mass g) c0

theorem Exposes.bound (H : Exposes δ K) (k0 : 0 ≤ k) (P : Peak δ k c f t) (c0 : 0 ≤ c)
    (pos : 0 < Fintype.card Q) :
    2*c*(mass f)^3 ≤ k*K*(Fintype.card Q : ℝ)^2 := by
  have m : 0 ≤ mass f := sum_nonneg fun x _ ↦ P.nn x
  rcases m.eq_or_lt with q|m
  · rw [← q]
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero]
    positivity
  rcases c0.eq_or_lt with q|cp
  · rw [← q,mul_zero,zero_mul]; positivity
  let n := (Fintype.card Q : ℝ)
  have np : 0 < n := by unfold n; exact_mod_cast pos
  let h := mass f / n
  have hp : 0 < h := div_pos m np
  have hi : h ≤ 1 := (div_le_one np).mpr (cap_mass P cp)
  have eq : mass f = h*n := (div_mul_cancel₀ _ np.ne').symm
  obtain ⟨S,J,A⟩ := H f P.nn h hp hi eq
  obtain ⟨w,_,p⟩ := P.scale k0 (S:=S) (p:=fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (h^2)
  simp only [one_mul,← Nat.cast_sum] at p
  have l : 2*h^2*c*mass f ≤ k*(K : ℝ) := by
    have b := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr A) k0
    linarith [J.pay P.nn hp hi w]
  apply le_trans _ (mul_le_mul_of_nonneg_right l (sq_nonneg n))
  rw [eq]
  exact le_of_eq (by ring)

theorem Exposes.cost (H : Exposes δ K) (size : 2 ≤ Fintype.card Q) (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      2*w.length^3 ≤ 27*K*(Fintype.card Q)^2*((Fintype.card Q).choose 2)^2 := by
  let B := (Fintype.card Q).choose 2
  have pos : 0 < (B : ℝ) := by exact_mod_cast Nat.choose_pos size
  let k := (B : ℝ)⁻¹
  have k0 : 0 ≤ k := (inv_pos.mpr pos).le
  have unit : k * B = 1 := inv_mul_cancel₀ pos.ne'
  obtain ⟨f,c,t,w,P,c0,r,d⟩ := penalty δ k0 v unit.le
  have b := H.bound k0 P c0 (by omega)
  have l : 2*(k*w.length)^3 ≤ 27*(k*K*(Fintype.card Q:ℝ)^2) := by linarith
  have u : 2*(w.length:ℝ)^3 ≤ 27*(K:ℝ)*(Fintype.card Q:ℝ)^2*(B:ℝ)^2 := by
    calc
      _ = 2*(k*w.length)^3*B^3 := by
        rw [mul_assoc,← mul_pow,mul_right_comm k (w.length:ℝ) B,unit,one_mul]
      _ ≤ 27*(k*K*(Fintype.card Q:ℝ)^2)*B^3 := mul_le_mul_of_nonneg_right l (by positivity)
      _ = _ := by
        linarith [congrArg (fun x : ℝ ↦ 27*(K:ℝ)*(Fintype.card Q:ℝ)^2*(B:ℝ)^2 * x) unit]
  exact ⟨w,r,by exact_mod_cast u⟩

#print axioms Exposes.cost

end Cerny124
