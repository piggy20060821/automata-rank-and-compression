/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinMatter180
public import DepthProfile180

/-!
# Converting the common all-price profile to linear errors on each dyadic scale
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

def Curve (δ : A → Q → Q) (f : Q → ℝ) (v : List A) (y : Q) (R τ : ℝ) :=
  ∀ u, (act δ (u++v) f y-act δ v f y)^2 ≤
    R/(Fintype.card Q:ℝ)^2*τ*lengthCost u*
      (1+(R/(Fintype.card Q:ℝ)^2/τ)*lengthCost u)

theorem price_num {s c a : ℝ}
    (pr : 1 ≤ R) (pt : 0 < τ) (small : τ ≤ 2*s)
    (pa : 0 ≤ a) (short : a ≤ 8*R*s) (h : c^2 ≤ a*τ*(1+a/τ)) :
    c^2 ≤ (16*R*s)^2 := by
  have rs : 0 ≤ s := by linarith only [pt,small]
  have up : τ+a ≤ 16*R*s := by
    linarith only [small,short,rs,mul_le_mul_of_nonneg_right pr rs]
  have a' : a ≤ 16*R*s := by linarith only [pt,up]
  apply h.trans
  rw [show a*τ*(1+a/τ) = a*(τ+a) by field_simp,sq]
  exact mul_le_mul a' up (by positivity) (pa.trans a')

theorem Curve.window (h : Curve δ f v y R τ) (pr : 1 ≤ R) (pt : 0 < τ)
    (np : 0 < Fintype.card Q) (small : τ*Fintype.card Q ≤ 2*m)
    (price : u.length+1 ≤ 8*m*Fintype.card Q) :
    (act δ (u++v) f y-act δ v f y)^2 ≤ (16*R*m/Fintype.card Q)^2 := by
  let n : ℝ := Fintype.card Q
  have pn : 0 < n := Nat.cast_pos.mpr np
  have rp : 0 < R := by linarith only [pr]
  have len : lengthCost u ≤ 8*m*n := by
    unfold lengthCost n
    exact_mod_cast price
  have base : τ ≤ 2*((m:ℝ)/n) := by
    rw [← mul_div_assoc,le_div_iff₀ pn]
    exact small
  rw [mul_div_assoc]
  apply price_num (a:=R/n^2 * lengthCost u) pr pt base
  · exact mul_nonneg (by positivity) (lc_pos _).le
  · apply (mul_le_mul_of_nonneg_left len (by positivity : 0 ≤ R/n^2)).trans
    apply le_of_eq
    field_simp
  apply (h u).trans
  unfold n
  apply le_of_eq
  ring

theorem Curve.high (h : Curve δ f v y R τ) (pr : 1 ≤ R) (pt : 0 < τ) (tl : τ ≤ 1)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (live : y ∈ out δ v)
    (price : u.length ≤ 2*Fintype.card Q*Fintype.card Q) (i : Q) :
    act δ u f i ≤ act δ v f y+16*R := by
  obtain ⟨z,_,hz⟩ := mem_go.mp live
  obtain ⟨w,len,go⟩ := sc.short i z
  have pn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨i⟩
  have np : 0 < (Fintype.card Q:ℝ) := Nat.cast_pos.mpr pn
  have short : (u++w).length+1 ≤ 8*Fintype.card Q*Fintype.card Q := by
    rw [List.length_append]
    have q : w.length+1 ≤ Fintype.card Q := by omega
    nlinarith only [price,q,pn]
  have small : τ*Fintype.card Q ≤ 2*(Fintype.card Q:ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [tl]) np.le
  have t := h.window pr pt pn small short
  rw [mul_div_cancel_right₀ _ np.ne'] at t
  have mark : run δ (w++v) i = y := by rw [run_cat,comp_apply,go,hz]
  have le := push_atom (act_nonneg δ u nn) mark
  rw [← act_cat,← List.append_assoc] at le
  linarith only [le,le_of_sq_le_sq t (show 0 ≤ 16*R by linarith only [pr])]

#print axioms Curve.window
#print axioms Curve.high

end Cerny180.Twin
