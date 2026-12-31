/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import VisibleSupport178
public import TinyTail178

/-!
# Applying the observed support bound to the letter that deletes a column
-/

@[expose] public section

noncomputable section

namespace Cerny178

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124
open Cerny177 Cerny177.Waves Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f : Q → ℝ} {K L H M j h : ℕ}

def Level (δ : A → Q → Q) (K : ℕ) (b : A) :=
  ∃ h ≤ K, Fintype.card Q ≤ (out δ (List.replicate h b)).card + K ∧
    (out δ (List.replicate h b)).card ≤ (out δ (List.replicate (h+1) b)).card + 1

theorem Stable.bill (a : Stable δ b v y h)
    (small : Fintype.card Q ≤ (out δ (List.replicate h b)).card + K)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mf : β * Fintype.card Q ≤ mass f) (s : Silent δ v y f x r e)
    (hr : 0 < r) (hu : r < 1) (pk : 0 < K) (hk : h ≤ K)
    (live : ∃ z, run δ (t++v) z = y) (dark : ∀ z, run δ ([b]++t++v) z ≠ y) :
    β^2*(1-r^2)*(r^(4*K*Fintype.card Q))^2 ≤ loss K*(4*e^2) := by
  obtain ⟨u,lu,hit⟩ := true_loss sc nn mf live
  have visible : ∃ z, run δ v z = y := by
    obtain ⟨i,hi⟩ := live
    exact ⟨run δ t i,by rwa [run_cat,Function.comp_apply] at hi⟩
  have vanish : virtualAt δ (ret (δ b)) (act δ u f) (t++v) y = 0 := by
    apply sum_eq_zero
    intro z _
    apply ite_eq_right
    obtain ⟨i,hi⟩ := ret_range (δ b) z
    rw [hi]
    exact dark i
  have q := a.arbitrary small s hr hu pk hk visible lu t
  rw [vanish,sub_zero] at q
  rw [mul_right_comm,mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pb hit 2)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le)))) q

theorem Level.loss_bound (one : Level δ K b) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (pb : 0 ≤ β) (mf : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1-1/(2*H*Fintype.card Q:ℝ)) e)
    (live : ∃ z, run δ (t++v) z = y) (dark : ∀ z, run δ ([b]++t++v) z ≠ y)
    (np : 0 < Fintype.card Q) (pk : 0 < K) (ph : 5 ≤ H) (bh : 4*K ≤ H) :
    β^2 ≤ mixedPrice K H*(Fintype.card Q:ℝ)*e^2 := by
  rcases le_or_gt (β^2) (32*(H:ℝ)*Fintype.card Q*e^2) with g|g
  · have cost : 0 ≤ constant K H := by unfold constant; positivity
    exact g.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left cost) (Nat.cast_nonneg _)) (sq_nonneg _))
  obtain ⟨h,hk,small,step⟩ := one
  have a : Stable δ b v y h := tail_equiv b h step sc nn pb mf s rfl np ph g
  have p : 1 ≤ H := by omega
  obtain ⟨hr,hu⟩ := good_discount np p
  have q := a.bill small sc nn pb mf s hr hu pk hk live dark
  let A := Real.sqrt (loss K)*e
  have aa : A^2 = (loss K:ℝ)*e^2 := by unfold A;rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have d := rational_price (β:=β) (e:=A) np p (Nat.mul_le_mul_right (Fintype.card Q) bh)
    (by rw [aa]; exact q.trans_eq (by ring))
  rw [aa] at d
  unfold mixedPrice constant
  linarith only [d,show 0 ≤ (Fintype.card Q:ℝ)*e^2 by positivity,
    show 0 ≤ 32*(H:ℝ)*Fintype.card Q*e^2 by positivity]

#print axioms Level.loss_bound

end Cerny178
