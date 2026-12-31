/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinCurve180
public import PricePeel179
public import TwinScale180

/-!
# A common price for every short periodic residual on one scale
-/

@[expose] public section

noncomputable section

namespace Cerny180.Twin

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny179.Priced
variable {a q : Q} {Y₀ : Finset Q} {z₀ : List A} {τ γ α R J W : ℝ} {l M₀ r₀ k : ℕ}

def toll (K : ℕ) (R : ℝ) := (2:ℝ)^(K+1)*(16*R)

theorem toll_one (pr : 1 ≤ R) (K : ℕ) : 1 ≤ toll K R := by
  unfold toll
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith only [pr])

theorem Curve.quiet (h : Curve δ f v y R τ) (freq : Frequencies δ b K v y)
    (pr : 1 ≤ R) (pt : 0 < τ) (np : 0 < Fintype.card Q)
    (small : τ*Fintype.card Q ≤ 2*m) (room : 2*K+4 ≤ m)
    (lu : u.length ≤ 4*m*Fintype.card Q) (lt : t.length ≤ Fintype.card Q) :
    |reading (act δ u f) (tap (δ b) (atCut δ (t++v) y) 0)| ≤
      toll K R*m/Fintype.card Q := by
  have budget := Nat.mul_le_mul_right (Fintype.card Q) room
  have base := h.window pr pt np small (u:=u++t) (by
    rw [List.length_append]
    nlinarith only [lu,lt,budget,np])
  have wave := (tracks δ b (t++v) y (act δ u f)).price (active_width δ b (t++v) y)
    (freq t (by omega)) base (by
      intro j lo hi
      rw [tracks_late _ _ _ _ _ j lo,← act_cat]
      have q := h.window pr pt np small (u:=u++List.replicate j b++t) (by
        simp only [List.length_append,List.length_replicate]
        nlinarith only [lu,lt,budget,np,hi])
      simpa only [List.append_assoc] using q)
  rw [tracks_initial,List.append_assoc,act_cat] at wave
  rw [reading,tap_atCut,List.replicate_zero,List.nil_append,contrast_sum]
  have pos : 0 < R := by linarith only [pr]
  unfold toll
  rw [mul_assoc,mul_div_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm (K+1),pow_mul,
    show (2:ℝ)^2=4 by norm_num]
  exact wave

theorem Curve.climb (h : Curve δ f v y R τ) (freq : Frequencies δ b K v y)
    (lost : Deleted δ b v y i j) (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (pr : 1 ≤ R) (pt : 0 < τ) (pb : 0 < β) (cap : β ≤ 1)
    (np : 0 < Fintype.card Q) (small : τ*Fintype.card Q ≤ 2*r₀) (room : 2*K+4 ≤ r₀) :
    Climb δ f r₀ β (toll K R) ((2/τ)^2) := by
  intro m rm _
  have cp : 0 < toll K R := lt_of_lt_of_le zero_lt_one (toll_one pr K)
  have sm : τ*Fintype.card Q ≤ 2*m :=
    small.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rm) (by norm_num))
  apply lost.flight sc nn pb (by positivity)
  · have h₀ : 1 ≤ (2/τ)*(toll K R*m/Fintype.card Q) := by
      rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
      linarith only [sm,mul_le_mul_of_nonneg_right (toll_one pr K) (Nat.cast_nonneg m)]
    apply cap.trans
    rw [mul_assoc,← sq,← mul_pow]
    exact one_le_pow₀ h₀
  intro u lu t lt
  exact h.quiet freq pr pt np sm (room.trans rm) lu lt

#print axioms Curve.quiet
#print axioms Curve.climb

end Cerny180.Twin
