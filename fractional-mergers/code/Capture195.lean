/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Catch195

/-!
# Fractional coverage of all small groups outside a minimum image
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

open Cerny106

variable [Fintype Q] {r k : ℕ}

theorem Extra.total (H : Extra δ r k p W) (hp : IsMin δ r P) (ps : P ⊆ S)
    {j : ℕ} (lo : 0 < j) (hi : j ≤ k) :
    ((S.card-r).choose j : ℝ) ≤ ∑ i, p i * ((S.card-(go δ S (W i)).card).choose j : ℝ) := by
  have sub : S \ P ⊆ univ \ P := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have l := sum_le_sum (s:=(S \ P).powersetCard j) (fun T ht ↦ H.2 P hp T
    ((mem_powersetCard.mp ht).1.trans sub)
    (by rw [(mem_powersetCard.mp ht).2]; exact lo)
    (by rw [(mem_powersetCard.mp ht).2]; exact hi))
  rw [sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_sdiff_of_subset ps,hp.1,sum_comm] at l
  refine l.trans (sum_le_sum fun i _ ↦ ?_)
  rw [← mul_sum,sum_boole]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (caught_count δ ps (W i) j)) (H.1 i)

theorem Extra.offer (H : Extra δ r k p W) (hp : IsMin δ r P) (ps : P ⊆ S)
    {j : ℕ} (lo : 0 < j) (hi : j ≤ k) (js : j ≤ S.card-r) :
    ∃ i, 0 < p i ∧ j ≤ S.card-(go δ S (W i)).card ∧
      ((W i).length:ℝ) ≤ (S.card-(go δ S (W i)).card).choose j /
        ((S.card-r).choose j : ℝ) * bill p W := by
  have pos : (0:ℝ) < (S.card-r).choose j := Nat.cast_pos.mpr (Nat.choose_pos js)
  obtain ⟨i,hi,pi,c⟩ := affordable H.1 W _ pos (H.total hp ps lo hi)
  refine ⟨i,hi,?_,c⟩
  by_contra! lt
  exact (Nat.cast_pos.mp pi).ne' (Nat.choose_eq_zero_of_lt lt)

#print axioms Extra.offer

end Play

end Cerny195
