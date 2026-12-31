/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GridPrice175

/-!
# An unconditional improvement over any grid row for a rank-stable suffix
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

theorem improve (hg : 0 ≤ γ) (hp : 0 < τ)
    (hk : 0 < k) (small : 2*(k:ℝ)*τ ≤ 1)
    (image : P = out δ p) (sz : 0 < P.card)
    (anchor : ∀ w : List A, (P.card:ℝ) - (go δ P (w++p)).card ≤ d + γ*w.length)
    (grid : OnGrid k g) (pos : 0 ≤ g) (mg : mass g = P.card)
    (a : Pays δ P p τ γ g L) :
    ∃ (S : Finset (List A)) (b : Q → ℝ) (D : ℝ),
      Frame δ g S ∧ b = blend δ S P (k*τ) g ∧ 0 ≤ b ∧ mass b = P.card ∧
      Pays δ P p τ γ b D ∧ 0 ≤ D ∧
      ∀ z : List A, ((P.card:ℝ)-(out δ z).card)*(τ/4) + 2*D ≤
        (S.card:ℝ)*(k*τ)*(L-D) + 4*(k*τ)*γ*↑(∑ v ∈ S, v.length) + 8*d := by
  have pk : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have pb : 0 ≤ (k:ℝ)*τ := (mul_pos pk hp).le
  have mm : 0 < mass g := by rw [mg]; exact Nat.cast_pos.mpr sz
  obtain ⟨S,fr⟩ := has_frame δ g
  obtain ⟨D,pay,w,ew⟩ := best δ P p τ hg (blend δ S P (k*τ) g)
  refine ⟨S,_,D,fr,rfl,blend_pos δ S P pb pos,blend_mass δ S pb mg,pay,pay.pos hp,
    fun z ↦ ?_⟩
  have sub : go δ P (w++p) ⊆ P := by
    rw [go_append]
    exact (go_sub ..).trans image.ge
  have first := (indicator hp sub).trans
    (mul_le_mul_of_nonneg_left (anchor w) (by norm_num : (0:ℝ) ≤ 2))
  have c := blend_charge fr mm grid hk hp small P z (w++p)
  rw [ew] at c
  linarith only [c,first,mul_le_mul_of_nonneg_left (a.bill S w) pb]

/-- A lower bound on all real rows converts the improvement into an explicit grid gap. -/
theorem gap (hg : 0 ≤ γ) (hp : 0 < τ)
    (hk : 0 < k) (small : 2*(k:ℝ)*τ ≤ 1)
    (image : P = out δ p) (sz : 0 < P.card)
    (anchor : ∀ w : List A, (P.card:ℝ) - (go δ P (w++p)).card ≤ d + γ*w.length)
    (grid : OnGrid k g) (pos : 0 ≤ g) (mg : mass g = P.card)
    (a : Pays δ P p τ γ g L)
    {V : ℝ} (low : ∀ (f : Q → ℝ) (D : ℝ), 0 ≤ f → mass f = P.card →
      Pays δ P p τ γ f D → V ≤ D) (z : List A) :
    ((P.card:ℝ)-(out δ z).card)*(τ/4) + 2*V ≤
      (Fintype.card Q:ℝ)*(k*τ)*(L-V) +
        4*(k*τ)*γ*↑((Fintype.card Q).choose 2) + 8*d := by
  obtain ⟨S,b,D,fr,_,hb,mb,pay,_,q⟩ :=
    improve hg hp hk small image sz anchor grid pos mg a
  have l := low b D hb mb pay
  have ll := low g L pos mg a
  have u : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have one := mul_le_mul_of_nonneg_left (sub_le_sub_left l L)
    (show 0 ≤ (S.card:ℝ)*(k*τ) by positivity)
  have two := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr fr.size : (S.card:ℝ) ≤ Fintype.card Q)
      (mul_pos u hp).le) (sub_nonneg.mpr ll)
  have three := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr fr.total : (↑(∑ v ∈ S, v.length):ℝ) ≤ (Fintype.card Q).choose 2)
    (show 0 ≤ 4*((k:ℝ)*τ)*γ by positivity)
  linarith only [q z,l,one,two,three]

#print axioms improve
#print axioms gap

end Cerny175.Grid
