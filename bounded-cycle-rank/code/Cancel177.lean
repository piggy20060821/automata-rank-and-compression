/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Recurrence177

/-!
# A signed test for any specified collection of periods
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {r x y : ℝ} {d j n k N : ℕ} {P : Finset ℕ}

/-- Annihilates every periodic reading with the specified period. -/
def Cancels (r : ℝ) (a : ℕ → ℝ) (d : ℕ) :=
  ∀ g : ℕ → ℝ, (∀ i, g (d+i) = g i) → readAt r a g = 0

theorem Cancels.pushed (h : Cancels r a d) (ha : Ends a) (j : ℕ) :
    Cancels r (push j a) d := by
  intro g hg
  rw [readAt_push j r ha, h (fun i ↦ g (j+i)), mul_zero]
  intro i
  simpa only [Nat.add_left_comm j d i] using hg (j+i)

theorem Cancels.hold (h : Cancels r a d) (ha : Ends a) (j k : ℕ) (x : ℝ) :
    Cancels r (pulse j x a k) d := by
  induction k with
  | zero =>
    intro g _
    simp [readAt,pulse]
  | succ k ih =>
    intro g hg
    have hb := ha.pulse_ends j x k
    have e := readAt_lin ha (hb.pushed j) 1 x r g
    rw [h g hg, ih.pushed hb j g hg] at e
    simpa only [one_mul,mul_zero,add_zero,pulse] using e

theorem notch_read (ha : Ends a) (d k : ℕ) (r : ℝ) (g : ℕ → ℝ) :
    readAt r (notch d k r a) g = r^d *
      (readAt r (pulse d (r^d) a k) g -
        readAt r (pulse d (r^d) a k) (fun i ↦ g (d+i))) := by
  have hb := ha.pulse_ends d (r^d) k
  have e := readAt_lin hb (hb.pushed d) (r^d) (-1) r g
  rw [readAt_push d r hb] at e
  rw [mul_sub]
  unfold notch
  simpa only [neg_one_mul, sub_eq_add_neg] using e

theorem notch_cancel (ha : Ends a) (d k : ℕ) (r : ℝ) : Cancels r (notch d k r a) d := by
  intro g hg
  have eq : (fun i ↦ g (d+i)) = g := funext hg
  rw [notch_read ha, eq, sub_self, mul_zero]

theorem Cancels.notch_cancel (h : Cancels r a d) (ha : Ends a) (j k : ℕ) :
    Cancels r (notch j k r a) d := by
  intro g hg
  have e := h.hold ha j k (r^j)
  rw [notch_read ha, e g hg, e (fun i ↦ g (j+i)), sub_self, mul_zero]
  intro i
  simpa only [Nat.add_left_comm j d i] using hg (j+i)

theorem bank (hr : 0 ≤ r) (hu : r ≤ 1) (hk : 0 < k) (hp : ∀ d ∈ P, 0 < d) :
    ∃ a, Ends a ∧ a 0 = r^(∑ d ∈ P, d) ∧ norm2 a ≤ ((1+r^k)^2)^P.card ∧
      ∀ d ∈ P, Cancels r a d := by
  induction P using Finset.induction_on with
  | empty =>
    let a (i : ℕ) : ℝ := if i = 0 then 1 else 0
    have ha : Ends a := ⟨1, fun i hi ↦ ite_eq_right (by omega)⟩
    refine ⟨a,ha,by simp [a],?_,by simp⟩
    unfold norm2
    rw [tsum_eq_single 0]
    · simp [a]
    · intro i hi
      simp [a,hi]
  | @insert d P hd ih =>
    have pd := hp d (mem_insert_self ..)
    obtain ⟨a,ha,h0,he,hc⟩ := ih (fun j hj ↦ hp j (mem_insert_of_mem hj))
    refine ⟨notch d k r a,ha.notched _ _ _,?_,?_,?_⟩
    · rw [notch_at_zero pd hk, h0, sum_insert hd, pow_add]
    · rw [card_insert_of_notMem hd, pow_succ']
      have p : r^(d*k) ≤ r^k :=
        pow_le_pow_of_le_one hr hu (Nat.le_mul_of_pos_left k pd)
      apply le_trans (notch_energy ha d k hr)
      apply mul_le_mul _ he (norm2_nonneg _) (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl p) _
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact notch_cancel ha _ _ _
      · exact (hc j h).notch_cancel ha _ _

open Filter Topology

theorem bank_tight (hr : 0 ≤ r) (hu : r < 1) (hp : ∀ d ∈ P, 0 < d) {z : ℝ}
    (hz : 1 < z) :
    ∃ a, Ends a ∧ a 0 = r^(∑ d ∈ P, d) ∧ norm2 a ≤ z ∧
      ∀ d ∈ P, Cancels r a d := by
  have h : Tendsto (fun k : ℕ ↦ ((1+r^k)^2)^P.card) atTop (𝓝 (1:ℝ)) := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one hr hu
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add t).pow 2).pow P.card
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hz))).exists
  obtain ⟨a,ha,h0,e,hc⟩ := bank hr hu.le hk hp
  exact ⟨a,ha,h0,le_trans e (le_of_lt he),hc⟩

#print axioms bank_tight

end Cerny177.Waves
