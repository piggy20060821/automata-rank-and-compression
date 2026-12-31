/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairResidual179

/-!
# A terminal reading transferred to a pair throughout the paid horizon
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

def contrast (δ : A → Q → Q) (b : A) (s : List A) (y i : Q) : ℝ :=
  (if run δ s (ret (δ b) i) = y then 1 else 0) -
  (if run δ s i = y then 1 else 0)

theorem contrast_sum (δ : A → Q → Q) (b : A) (s : List A) (y : Q) (g : Q → ℝ) :
    (∑ i, g i * contrast δ b s y i) =
    virtualAt δ (ret (δ b)) g s y - act δ s g y := by
  rw [virtualAt, act_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  simp only [contrast,mul_sub,mul_ite,mul_one,mul_zero]

theorem Accurate.gap_pair (a : Accurate δ v y f T ε) (gap : Gap δ b t v y)
    (small : (active δ b (t++v) y).card ≤ K)
    (defect : Fintype.card Q ≤ (out δ [b]).card+2)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β*Fintype.card Q ≤ mass f)
    (enough : Fintype.card Q ≤ L) (tiny : e < β) (pe : 0 ≤ e)
    (err : (4:ℝ)^(K+1)*ε^2*T ≤ e^2)
    (pay : (L:ℝ)+1+t.length+(2*(K:ℝ)+1)*Fintype.card Q ≤ T) :
    ∃ i j, i ≠ j ∧ univ \ out δ [b] = {i,j} ∧ Balanced δ f L e i j := by
  let D := contrast δ b (t++v) y
  have sign : Signed D := by
    intro z
    unfold D contrast
    split <;> split <;> norm_num
  have nonzero : ∃ z, D z ≠ 0 := by
    obtain ⟨z,hz⟩ := gap.some_diff
    refine ⟨z,?_⟩
    unfold D contrast
    split <;> split
    · exact (hz (iff_of_true ‹_› ‹_›)).elim
    · norm_num
    · norm_num
    · exact (hz (iff_of_false ‹_› ‹_›)).elim
  have zero (z : Q) : D (δ b z) = 0 := by
    unfold D contrast
    rw [if_congr (gap.same z) rfl rfl,sub_self]
  have bound (u : List A) (lu : u.length ≤ L) : |∑ z, act δ u f z * D z| ≤ e := by
    have cost : lengthCost u + t.length + (2*(K:ℝ)+1)*Fintype.card Q ≤ T := by
      apply le_trans _ pay
      unfold lengthCost
      linarith only [show (u.length:ℝ) ≤ L by exact_mod_cast lu]
    have h := (a.virtual_price small cost).trans
      ((mul_le_mul_of_nonneg_left cost (by positivity : (0:ℝ) ≤ 4^(K+1)*ε^2)).trans err)
    rw [List.append_assoc,act_cat,← contrast_sum] at h
    exact (sq_le_sq.mp h).trans_eq (abs_of_nonneg pe)
  obtain ⟨i,j,ne,eq,_,_,p⟩ := pair_residual sign nonzero zero defect sc nn mass_floor
    enough tiny bound
  exact ⟨i,j,ne,eq,p⟩

#print axioms Accurate.gap_pair

end Cerny179.Priced
