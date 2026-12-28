/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Balls174

/-!
# A weighted thin boundary by geometric growth
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset
open scoped Classical
universe u
variable {V : Type u} {R : V → V → Prop} {x y z : V} {a b i j h n m d : ℕ} {P S T U : Finset V}
variable {α : ℝ} {w : V → ℝ}

theorem slow_step (b : ℕ → ℝ) (ha : 0 ≤ α) (hg : α^h*b h < b 0) :
    ∃ i < h, α*b (i+1) ≤ b i := by
  by_contra! bad
  have aux (j : ℕ) (hj : j ≤ h) : b 0 ≤ α^j*b j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ α^j*b j := ih (by omega)
        _ ≤ α^j*(α*b (j+1)) := mul_le_mul_of_nonneg_left
          (bad j hj).le (pow_nonneg ha _)
        _ = _ := by rw [pow_succ, mul_assoc]
  exact hg.not_ge (aux h le_rfl)

theorem thin_shell (R : V → V → Prop) (ha : 0 ≤ α)
    (hn : α^h*P.card < 1) (hw : ∀ y ∈ P, 0 ≤ w y)
    (hm : 0 < ∑ y ∈ P, w y) :
    ∃ x ∈ P, ∃ i < h, α*(∑ y ∈ ball R P x (i+1), w y) ≤ ∑ y ∈ ball R P x i, w y := by
  have hp : P.Nonempty := by
    by_contra em
    simp [not_nonempty_iff_eq_empty.mp em] at hm
  obtain ⟨x,hx,hmax⟩ := exists_max_image P w hp
  have hb : ∑ y ∈ P, w y ≤ P.card*w x := by
    simpa using sum_le_sum (s := P) (g := fun _ => w x) hmax
  have wx : 0 < w x := by
    by_contra! hbad
    exact (hm.trans_le hb).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbad)
  refine ⟨x, hx, slow_step (fun i => ∑ y ∈ ball R P x i, w y) ha ?_⟩
  calc
    α^h*(∑ y ∈ ball R P x h, w y) ≤ α^h*(P.card*w x) :=
      mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg ball_sub (fun y hy _ => hw y hy)).trans hb)
        (pow_nonneg ha _)
    _ = α^h*P.card*w x := (mul_assoc _ _ _).symm
    _ < 1*w x := mul_lt_mul_of_pos_right hn wx
    _ = ∑ y ∈ ({x} : Finset V), w y := by simp
    _ ≤ ∑ y ∈ ball R P x 0, w y :=
      sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr (in_ball hx))
        (fun y hy _ => hw y (ball_sub hy))

end Cerny174
