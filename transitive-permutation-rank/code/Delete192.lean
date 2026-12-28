/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Scale192

/-!
# Paying for an actual decrease of the current rank
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

variable {P : Protocol δ q L I J} {π : I → ℝ} {s : ℕ}

theorem least_cell (δ : A → Q → Q) (p : List A) (nn : 0 ≤ f)
    (prob : mass f = 1) (pos : 0 < (out δ p).card) :
    ∃ y ∈ out δ p, (out δ p).card * test (pre δ p {y}) f ≤ 1 := by
  obtain ⟨y,mem,low⟩ := exists_min_image (out δ p) (act δ p f) (card_pos.mp pos)
  refine ⟨y,mem,?_⟩
  rw [test_pre,eval_test,sum_singleton]
  calc
    _ = ∑ _j ∈ out δ p, act δ p f y := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ j ∈ out δ p, act δ p f j := sum_le_sum low
    _ ≤ ∑ j, act δ p f j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ act_nonneg δ p nn i
    _ = 1 := (mass_act δ p f).trans prob

theorem cell_lost {y : Q} (mem : y ∈ out δ p)
    (avoid : ∀ x, run δ u x ∉ pre δ p {y}) :
    (out δ (u++p)).card < (out δ p).card := by
  apply card_lt_card
  constructor
  · rw [out_append]
    exact go_sub ..
  · intro sub
    obtain ⟨i,_,e⟩ := mem_go.mp (sub mem)
    rw [run_cat,Function.comp_apply] at e
    exact avoid i (mem_pre.mpr (mem_singleton.mpr e))

theorem small_test {a : ℝ} (le : n ≤ s*m) (nn : 0 ≤ a) (cap : m*a ≤ 1) :
    n*a ≤ s := by
  calc
    _ ≤ (s:ℝ)*m*a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le) nn
    _ ≤ s := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) cap

/-- A prefix deletes an output of the current word. Its own length
does not depend on the cost of the current word p. -/
theorem Steady.reduce [Nonempty Q] (st : Steady P π) (sc : TransitiveAction δ)
    (h : Scale q (Fintype.card Q) t s)
    (gap : (out δ z).card < (out δ p).card)
    (large : Fintype.card Q ≤ s*(out δ p).card) :
    ∃ u : List A, s*u.length ≤ 2*Fintype.card Q*L ∧
      (out δ (u++p)).card < (out δ p).card := by
  obtain ⟨y,mem,cap⟩ := least_cell δ p (origin_nn st.nn _)
    (origin_total P.live st.total) (by omega)
  have low := st.test_nn (pre δ p {y})
  have strict : (out δ z).card * test (pre δ p {y}) (origin P.R π) < 1 := by
    rcases low.eq_or_lt with zero|pos
    · rw [← zero,mul_zero]
      exact zero_lt_one
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast gap) pos).trans_le cap
  obtain ⟨u,price,avoid⟩ := st.avoid_short sc h (small_test large low cap) strict
  exact ⟨u,price,cell_lost mem avoid⟩

#print axioms Steady.reduce

end Many

end Cerny192
