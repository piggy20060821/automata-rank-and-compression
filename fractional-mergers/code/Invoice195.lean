/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MergeSets195

/-!
# Converting a weighted total into one genuine discounted word
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

variable {k : ℕ}

theorem bill_nn (nn : ∀ i, 0 ≤ p i) (W : I → List A) : 0 ≤ bill p W :=
  sum_nonneg fun i _ ↦ mul_nonneg (nn i) (Nat.cast_nonneg _)

theorem affordable (nn : ∀ i, 0 ≤ p i) (W : I → List A) (d : I → ℝ)
    (pos : 0 < b) (total : b ≤ ∑ i, p i * d i) :
    ∃ i, 0 < p i ∧ 0 < d i ∧ ((W i).length:ℝ) ≤ d i/b * bill p W := by
  have e : ∃ i, 0 < p i * d i := by
    by_contra! bad
    exact (pos.trans_le total).not_ge (sum_nonpos (fun i _ ↦ bad i))
  by_contra! no
  have strict (i) (he : 0 < p i * d i) :
      p i * d i * bill p W < p i * (W i).length * b := by
    have pi : 0 < p i := lt_of_le_of_ne (nn i) (fun eq ↦ by simp [← eq] at he)
    have di := pos_of_mul_pos_right he (nn i)
    have h := no i pi di
    rw [div_mul_eq_mul_div,div_lt_iff₀ pos] at h
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left h pi
  have weak (i) (_ : i ∈ univ) : p i * d i * bill p W ≤ p i * (W i).length * b := by
    rcases lt_or_ge 0 (p i * d i) with lt|ng
    · exact (strict i lt).le
    exact (mul_nonpos_of_nonpos_of_nonneg ng (bill_nn nn W)).trans
      (mul_nonneg (mul_nonneg (nn i) (Nat.cast_nonneg _)) pos.le)
  obtain ⟨i,hi⟩ := e
  have bad := sum_lt_sum weak ⟨i,mem_univ _,strict i hi⟩
  rw [← sum_mul,← sum_mul] at bad
  have ok := mul_le_mul_of_nonneg_right total (bill_nn nn W)
  rw [mul_comm b] at ok
  exact bad.not_ge ok

theorem Joint.offer (H : Joint δ k p W) (S : Finset Q) {j : ℕ}
    (lo : 2 ≤ j) (hi : j ≤ k) (js : j ≤ S.card) :
    ∃ i, 0 < p i ∧ 0 < (S.card-(go δ S (W i)).card+1).choose j ∧
      ((W i).length:ℝ) ≤
       (S.card-(go δ S (W i)).card+1).choose j / (S.card.choose j:ℝ) * bill p W := by
  have pos : (0:ℝ) < S.card.choose j := Nat.cast_pos.mpr (Nat.choose_pos js)
  obtain ⟨i,hi,pi,c⟩ := affordable H.1 W _ pos (H.total S lo hi)
  exact ⟨i,hi,Nat.cast_pos.mp pi,c⟩

#print axioms Joint.offer

end Play

end Cerny195
