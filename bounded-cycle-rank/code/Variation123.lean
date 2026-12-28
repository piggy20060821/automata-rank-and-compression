/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Peak123

/-!
# One simultaneous first variation chooses a responding word
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

open Filter Topology

theorem quadratic_gain {a b d : ℝ} (h : t < a ∨ (t = a ∧ 0 < b)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, t < a + r*b - r^2*d := by
  rcases h with h|⟨rfl,h⟩
  · have e : Continuous fun r : ℝ ↦ a + r*b - r^2*d :=
      (continuous_const.add (continuous_id.mul continuous_const)).sub
        ((continuous_id.pow 2).mul continuous_const)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact continuousAt_const.eventually_lt e.continuousAt (by simpa using h)
  have e : Continuous fun r : ℝ ↦ r*d := continuous_id.mul continuous_const
  have a : ∀ᶠ r : ℝ in 𝓝 0, r*d < b :=
    e.continuousAt.eventually_lt continuousAt_const (by simpa using h)
  have p : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [p,a.filter_mono nhdsWithin_le_nhds] with r rp rd
  linarith [mul_lt_mul_of_pos_left rd rp]

omit [DecidableEq Q] in
theorem allowed (hf : 0 ≤ f) (hd : ∀ x, f x = 0 → 0 ≤ d x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 ≤ f + r • d := by
  change ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x, (0:ℝ) ≤ f x + r*d x
  rw [eventually_all]
  intro x
  rcases (show 0 ≤ f x from hf x).eq_or_lt with h|h
  · have p : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    filter_upwards [p] with r rp
    exact add_nonneg h.le (mul_nonneg rp.le (hd x h.symm))
  filter_upwards [quadratic_gain (t:=0) (a:=f x) (b:=d x) (d:=0) (Or.inl h)] with r hr
  simpa using hr.le

theorem Peak.reply (P : Peak δ k c f t) (k0 : 0 ≤ k) (hd : ∀ x, f x = 0 → 0 ≤ d x) :
    ∃ w, score δ k c f w = t ∧ slope δ c f d w ≤ 0 := by
  obtain ⟨E,_,h⟩ := small_menu δ k0 c
  by_contra! fail
  have good : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u ∈ E, t < score δ k c (f + r • d) u := by
    rw [eventually_all_finset]
    intro u _
    have l : t < score δ k c f u ∨
        (t = score δ k c f u ∧ 0 < slope δ c f d u) := by
      rcases (P.low u).lt_or_eq with b|b
      · exact Or.inl b
      exact Or.inr ⟨b,fail u b.symm⟩
    filter_upwards [quadratic_gain (d:=∑ x ∈ mobile δ u, (act δ u d x)^2) l] with r a
    exact a.trans_le (slope_lower δ k c f d u r)
  obtain ⟨r,nn,pp⟩ := ((allowed P.nn hd).and good).exists
  obtain ⟨v,l⟩ := P.high _ nn
  obtain ⟨u,m,s⟩ := h _ v
  exact (pp u m).not_ge (s.trans l)

#print axioms Peak.reply

end Cerny123
