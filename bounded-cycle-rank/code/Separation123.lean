/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Trials123
public import Frame123

/-!
# An exact certificate of progress, with a separated-prior sufficient condition
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

def Separated (δ : A → Q → Q) (f : Q → ℝ) (h : ℝ) : Prop :=
  ∀ u v : List A, ∀ x : Q, 0 < act δ v f x → act δ v f x < 1 →
    act δ (u++v) f x ≠ act δ v f x →
    h ≤ 1-act δ v f x ∧ h ≤ |act δ (u++v) f x - act δ v f x|

variable {S : Finset (List A)} {p : List A → ℝ}

theorem Peak.trial (P : Peak δ k c f t) (k0 : 0 ≤ k) (hp : ∀ u ∈ S, 0 ≤ p u)
    (enough : ∀ w, score δ k c f w = t →
      4*h^2 * gain δ f w ≤ (∑ u ∈ S, p u * waste δ f w u) + R) :
    4*h^2*c*mass f ≤ k * (∑ u ∈ S, p u * u.length) + R := by
  obtain ⟨w,e,a⟩ := P.scale k0 hp (2*h^2)
  linarith [enough w e]

theorem change_column (D : Separated δ f h) (h0 : 0 ≤ h)
    (nn : 0 ≤ f) (m : u ∈ S) (ch : act δ (u++w) f x ≠ act δ w f x) :
    4*h^2 * (shade (act δ w f x) * act δ w f x) ≤
    ∑ v ∈ S, gap (act δ w f x) (act δ (v++w) f x) := by
  apply le_trans _ (single_le_sum
    (f:=fun v ↦ gap (act δ w f x) (act δ (v++w) f x)) (fun _ _ ↦ gap_nn ..) m)
  by_cases l : act δ w f x < 1
  · rcases (show 0 ≤ act δ w f x from act_nonneg δ w nn x).eq_or_lt with e|p
    · rw [← e,mul_zero,mul_zero]
      exact gap_nn ..
    exact step_pay l (D _ _ _ p l ch).1 (D _ _ _ p l ch).2 h0
  rw [shade_high (le_of_not_gt l),zero_mul,mul_zero]
  exact gap_nn ..

theorem absent (δ : A → Q → Q) (f : Q → ℝ) (bad : x ∉ go δ univ v) :
    act δ v f x = 0 := by
  rw [act_apply]
  exact sum_eq_zero fun y my ↦ ite_eq_right fun e ↦ bad (mem_go.mpr ⟨y,my,e⟩)

theorem Frame.account (H : Frame δ f S) (D : Separated δ f h) (h0 : 0 ≤ h)
    (nn : 0 ≤ f) (m : 0 < mass f) (w : List A) :
    4*h^2 * gain δ f w ≤ ∑ u ∈ S, waste δ f w u := by
  simp only [gain,waste,mul_sum]
  rw [sum_comm (s:=S)]
  apply sum_le_sum
  intro x mx
  by_cases old : ∀ u ∈ S, act δ (u++w) f x = act δ w f x
  · obtain ⟨v,l⟩ := mem_mobile.mp mx
    have z := (H.detect m _ _ old v).symm.trans (absent δ f l)
    rw [z,mul_zero,mul_zero]
    exact sum_nonneg fun _ _ ↦ gap_nn ..
  push Not at old
  obtain ⟨u,q,r⟩ := old
  exact change_column D h0 nn q r

theorem Peak.separated (P : Peak δ k c f t) (k0 : 0 ≤ k)
    (D : Separated δ f h) (h0 : 0 ≤ h) :
    4*h^2*c*mass f ≤ k * ((Fintype.card Q).choose 2 : ℕ) := by
  have nn : 0 ≤ mass f := sum_nonneg fun x _ ↦ P.nn x
  rcases nn.eq_or_lt with z|m
  · rw [← z,mul_zero]
    positivity
  obtain ⟨S,H⟩ := has_frame δ f
  have enough : ∀ w, score δ k c f w = t → 4*h^2 * gain δ f w ≤
      (∑ u ∈ S, 1 * waste δ f w u) + 0 := by
    intro w _
    simpa only [one_mul,add_zero] using H.account D h0 P.nn m w
  have o := P.trial k0 (S:=S) (p:=fun _ ↦ 1) (fun _ _ ↦ zero_le_one) enough
  simp only [one_mul,add_zero,← Nat.cast_sum] at o
  apply o.trans
  gcongr
  exact H.total

#print axioms Peak.separated

end Cerny123
