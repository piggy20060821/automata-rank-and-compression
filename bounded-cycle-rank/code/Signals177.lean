/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Forecast177

/-!
# Exact stability inequalities for superpositions of periodic sequences
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

variable {g t : ℕ → ℝ} {m e z : ℝ} {ι : Type*}

/-- Membership in the kernel of all the period-cancellation tests. -/
def Signal (P : Finset ℕ) (g : ℕ → ℝ) :=
  ∀ r a, Ends a → (∀ d ∈ P, Cancels r a d) → readAt r a g = 0

theorem signal_of_repeat (hd : d ∈ P) (h : ∀ i, g (d+i) = g i) : Signal P g :=
  fun _ _ _ hc ↦ hc d hd _ h

theorem signal_const (s : P.Nonempty) (x : ℝ) : Signal P (fun _ ↦ x) := by
  obtain ⟨d,hd⟩ := s
  exact signal_of_repeat hd (fun _ ↦ rfl)

theorem Signal.sub (h : Signal P g) (b : Signal P t) : Signal P (fun i ↦ g i - t i) := by
  intro r a ha hc
  unfold readAt
  simp only [mul_sub]
  rw [(ha.readings r g).tsum_sub (ha.readings r t)]
  exact congrArg₂ (· - ·) (h r a ha hc) (b r a ha hc) |>.trans (sub_zero _)

theorem signals (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, Signal P (f i)) :
    Signal P (fun j ↦ ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro r a _ _
    simp [readAt]
  | @insert i s hi ih =>
    intro r a ha hc
    have p := h i (mem_insert_self ..) r a ha hc
    have q := ih (fun j hj ↦ h j (mem_insert_of_mem hj)) r a ha hc
    unfold readAt at p q ⊢
    simp only [sum_insert hi, mul_add]
    rw [(ha.readings r (f i)).tsum_add (ha.readings r (fun j ↦ ∑ k ∈ s, f k j)),
      p, q, add_zero]

theorem Signal.forecast (hp : ∀ d ∈ P, 0 < d) (sig : Signal P g)
    (hr : 0 ≤ r) (hu : r < 1) (h : ∀ i < n, |g (i+1)| ≤ e)
    (b : ∀ i ≥ n, |g (i+1)| ≤ m) :
    (r^(∑ d ∈ P, d) * g 0)^2 * (1-r^2) ≤
      (1 - (r^(∑ d ∈ P, d))^2) * ((r*e)^2 + (r^(n+1)*m)^2) := by
  let x := (r*e)^2 + (r^(n+1)*m)^2
  let z := (r^(∑ d ∈ P, d))^2
  have hx : 0 ≤ x := by unfold x; positivity
  let y := (r^(∑ d ∈ P, d) * g 0)^2 * (1-r^2)
  have any (u : ℝ) (hu' : 1 < u) : y ≤ (u-z)*x := by
    obtain ⟨a,ha,h0,he,hc⟩ := bank_tight hr hu hp hu'
    have e' := Waves.forecast ha hr hu.le (sig _ _ ha hc) h b
    rw [h0] at e'
    exact e'.trans (mul_le_mul_of_nonneg_right (sub_le_sub he le_rfl) hx)
  change y ≤ (1-z)*x
  by_cases eq : x = 0
  · simpa only [eq,mul_zero] using any 2 (by norm_num)
  have px : 0 < x := lt_of_le_of_ne hx (Ne.symm eq)
  by_contra! hneg
  let t := (y-(1-z)*x)/(2*x)
  have pt : 0 < t := div_pos (sub_pos.mpr hneg) (by positivity)
  have ht : t*(2*x) = y-(1-z)*x := div_mul_cancel₀ _ (by positivity)
  nlinarith only [ht, hneg, any (1+t) (by linarith only [pt])]

theorem Signal.predict (hp : ∀ d ∈ P, 0 < d) (sig : Signal P g)
    (hr : 0 ≤ r) (hu : r < 1) (h : ∀ i < n, |g (i+1)| ≤ e)
    (b : ∀ i ≥ n, |g (i+1)| ≤ m) :
    (r^(∑ d ∈ P, d) * g 0)^2 ≤
      ((∑ d ∈ P, d) : ℕ) * (e^2 + (r^n*m)^2) := by
  let D := ∑ d ∈ P, d
  have h' := sig.forecast hp hr hu h b
  have l : 0 < 1-r^2 := sub_pos.mpr (pow_lt_one₀ hr hu (by decide))
  apply le_of_mul_le_mul_right _ l
  apply h'.trans
  have t : (1-(r^D)^2) ≤ (D:ℝ)*(1-r^2) := by
    rw [← pow_mul, Nat.mul_comm D 2, pow_mul, ← geom_sum_mul_neg]
    apply mul_le_mul_of_nonneg_right _ l.le
    exact (sum_le_card_nsmul _ _ 1 (fun i _ ↦
      pow_le_one₀ (sq_nonneg _) (sub_nonneg.mp l.le))).trans_eq (by simp)
  have u : (r*e)^2 + (r^(n+1)*m)^2 ≤ e^2 + (r^n*m)^2 := by
    calc
      _ = r^2 * (e^2 + (r^n*m)^2) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (sub_nonneg.mp l.le)
  apply le_trans (mul_le_mul t u (by positivity) (by positivity))
  dsimp [D]
  exact le_of_eq (by ring)

#print axioms Signal.forecast
#print axioms Signal.predict

end Cerny177.Waves
