/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Kernel192

/-!
# One real word is applied to every starting point of every cycle
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

namespace Front

variable [Fintype Q] [Fintype I] [Fintype J] {P : Orbits δ a R}

/-- The common entry power puts every image on some cycle. The spin is performed
after that entry, with one common draw for all states. -/
def word (D : Front P q J) (z : J × Spin R) : List A :=
  (D.u z.1 ++ rep a (Fintype.card Q)) ++ rep a (tick R z.2)

def weight (D : Front P q J) (z : J × Spin R) : ℝ :=
  D.p z.1 * (Fintype.card (Spin R) : ℝ)⁻¹

theorem weight_pos (D : Front P q J) (z : J × Spin R) : 0 < D.weight z :=
  mul_pos (D.positive z.1) (inv_pos.mpr (spin_card_pos P.live))

theorem weight_total (D : Front P q J) : ∑ z, D.weight z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, ← sum_mul, D.total, one_mul, mul_inv_cancel₀ (spin_card_pos P.live).ne']

theorem word_cost (D : Front P q J) (cost : a.length ≤ b) (z : J × Spin R) :
    (D.word z).length ≤ (2 * b + 1) * Fintype.card Q := by
  simp only [word, List.length_append, rep_length]
  have h : tick R z.2 ≤ Fintype.card Q := tick_le z.2 P.apart
  calc
    _ ≤ Fintype.card Q + Fintype.card Q * b + Fintype.card Q * b :=
      Nat.add_le_add (Nat.add_le_add (D.cost _).le (Nat.mul_le_mul_left _ cost))
        (Nat.mul_le_mul h cost)
    _ = _ := by ring

theorem word_support (D : Front P q J) (v : List A) (short : v.length < Fintype.card Q) :
    ∃ z, run δ (D.word z) = run δ (v ++ rep a (Fintype.card Q)) := by
  obtain ⟨j, hj⟩ := D.full v short
  refine ⟨(j, spinStart P.live), ?_⟩
  simp only [word, tick_spinStart]
  rw [show rep a 0 = [] from rfl, List.append_nil, run_cat, run_cat, hj]

variable [DecidableEq Q]

theorem spin_read (D : Front P q J) (F : Finset Q) (i : I) (j : J) :
    (Fintype.card (Spin R) : ℝ)⁻¹ * ∑ r : Spin R, freq R (pre δ (D.word (j, r)) F) i =
      ((R i).card : ℝ)⁻¹ * ∑ x ∈ R i, freq R F (P.land (run δ (D.u j) x)) := by
  simp only [freq_pre, word, run_cat, Function.comp_apply]
  rw [← mul_sum, mul_left_comm, sum_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  exact spin_freq P.live (P.cycle _) (P.lands _) F

theorem transition (D : Front P q J) (F : Finset Q) (i : I) :
    ∑ z, D.weight z * freq R (pre δ (D.word z) F) i =
      ∑ k, D.kernel i k * freq R F k := by
  rw [Fintype.sum_prod_type, D.kernel_read i (freq R F)]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [weight, mul_assoc, ← mul_sum, D.spin_read]

end Front

end Many

end Cerny192
