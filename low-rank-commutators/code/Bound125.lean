/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Signals125

/-!
# Total real testing cost for attaining a target rank
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {I J : Type*}

def Enough (I J : Type*) (δ : A → Q → Q) (L : ℝ) : Prop :=
  ∀ f : Q → ℝ, 0 ≤ f → ∀ h : ℝ, 0 < h → h ≤ 1 → mass f = h * Fintype.card Q →
    ∃ (T : Finset J) (S : Finset I) (p d : J → I → ℝ) (U : J → I → List A),
      (∀ j ∈ T, Signal S (p j) (d j)) ∧ Detect δ f h T S p d U ∧
      (∑ ji ∈ T ×ˢ S, p ji.1 ji.2 * (U ji.1 ji.2).length) ≤ L

theorem Enough.bound (H : Enough I J δ L) (k0 : 0 ≤ k) (L0 : 0 ≤ L)
    (P : Peak δ k c f t) (c0 : 0 ≤ c) (pos : 0 < Fintype.card Q) :
    2*c*(mass f)^3 ≤ k*L*(Fintype.card Q : ℝ)^2 := by
  have m : 0 ≤ mass f := sum_nonneg fun x _ ↦ P.nn _
  rcases m.eq_or_lt with q|m
  · rw [← q]; simp only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero]; positivity
  rcases c0.eq_or_lt with q|cp
  · rw [← q,mul_zero,zero_mul]; positivity
  let n := (Fintype.card Q : ℝ)
  have np : 0 < n := by unfold n; exact_mod_cast pos
  let h := mass f / n
  have hp : 0 < h := div_pos m np
  have hi : h ≤ 1 := (div_le_one np).mpr (cap_mass P cp)
  have eq : mass f = h*n := (div_mul_cancel₀ _ np.ne').symm
  obtain ⟨T,S,p,d,U,Z,D,F⟩ := H f P.nn h hp hi eq
  obtain ⟨w,_,r⟩ := experiments P k0 (T ×ˢ S) (fun ji ↦ U ji.1 ji.2)
    (fun ji ↦ p ji.1 ji.2)
      (fun ji j ↦ (Z _ (mem_product.mp j).1).nn _ (mem_product.mp j).2) (h^2)
  have l : 2*h^2*c*mass f ≤ k*L := by
    linarith only [D.amount Z P.nn hp.le hi w, r, mul_le_mul_of_nonneg_left F k0]
  apply le_trans _ (mul_le_mul_of_nonneg_right l (sq_nonneg n))
  rw [eq]
  exact le_of_eq (by ring)

theorem Enough.cost (H : Enough I J δ L) (L0 : 0 ≤ L) (size : 2 ≤ Fintype.card Q)
    (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      2*(w.length:ℝ)^3 ≤ 27*L*(Fintype.card Q:ℝ)^2*((Fintype.card Q).choose 2:ℝ)^2 := by
  let B := (Fintype.card Q).choose 2
  have pos : 0 < (B : ℝ) := by exact_mod_cast Nat.choose_pos size
  let k := (B : ℝ)⁻¹
  have k0 : 0 ≤ k := (inv_pos.mpr pos).le
  have unit : k * B = 1 := inv_mul_cancel₀ pos.ne'
  obtain ⟨f,c,t,w,P,c0,r,d⟩ := penalty δ k0 v unit.le
  have b := H.bound k0 L0 P c0 (by omega)
  have l : 2*(k*w.length)^3 ≤ 27*(k*L*(Fintype.card Q:ℝ)^2) := by linarith
  refine ⟨w,r,?_⟩
  calc
    _ = 2*(k*w.length)^3*B^3 := by
      rw [mul_assoc,← mul_pow,mul_right_comm k (w.length:ℝ) B,unit,one_mul]
    _ ≤ 27*(k*L*(Fintype.card Q:ℝ)^2)*B^3 := mul_le_mul_of_nonneg_right l (by positivity)
    _ = _ := by
      linarith [congrArg (fun x : ℝ ↦ 27*L*(Fintype.card Q:ℝ)^2*(B:ℝ)^2 * x) unit]

#print axioms Enough.cost

end Cerny125
