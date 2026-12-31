/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Signals177

/-!
# A forecast theorem with geometrically weighted errors
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

variable {g : ℕ → ℝ} {h e : ℝ}

/-- Discount the observations at rate h and their relative error at rate r.
The estimate does not require a common multiple of the listed periods. -/
theorem Signal.discount (hp : ∀ d ∈ P, 0 < d) (sig : Signal P g)
    (hr : 0 < r) (hu : r < 1) (ph : 0 < h) (lh : h ≤ 1)
    (quiet : ∀ i, |g (i+1)| * h^(i+1) ≤ e) :
    ((r*h)^(∑ d ∈ P, d) * g 0)^2 * (1-r^2) ≤ (r*e)^2 := by
  let x := r*h
  have px : 0 < x := mul_pos hr ph
  have ux : x < 1 := (mul_le_of_le_one_right hr.le lh).trans_lt hu
  let D := ∑ d ∈ P, d
  have z : (1:ℝ) < 1+(x^D)^2 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨a,ha,h0,he,hc⟩ := bank_tight px.le ux hp z
  let u (i : ℕ) := h^i * g i
  have sig' : readAt r a u = 0 := by
    have eq := sig x a ha hc
    simpa only [u, readAt, x, mul_pow, mul_assoc] using eq
  have hl : ∀ i ≥ 0, |u (i+1)| ≤ e := by
    intro i _
    unfold u
    rw [abs_mul, abs_of_nonneg (pow_nonneg ph.le _), mul_comm]
    exact quiet i
  have ht := Waves.forecast (n := 0) (e := 0) ha hr.le hu.le sig'
    (fun i hi ↦ (Nat.not_lt_zero _ hi).elim) hl
  rw [h0, show u 0 = g 0 by simp [u], mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Nat.zero_add, pow_one] at ht
  apply ht.trans
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_iff_le_add.mpr he)

theorem Signal.weighted (hp : ∀ d ∈ P, 0 < d) (sig : Signal P g)
    (hr : 0 < r) (hu : r < 1)
    (quiet : ∀ i, |g (i+1)| * r^(i+1) ≤ e) :
    (r^(2 * ∑ d ∈ P, d) * g 0)^2 * (1-r^2) ≤ e^2 := by
  have h := sig.discount hp hr hu hr hu.le quiet
  rw [pow_mul]
  rw [← sq r] at h
  apply h.trans
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.le hu.le)

#print axioms Signal.discount
#print axioms Signal.weighted

end Cerny177.Waves
