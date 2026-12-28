/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Invoice190

/-!
# A quantitative obstruction to uniformly quiet observations
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

theorem Exposes.price (pay : Exposes δ (H*Fintype.card Q) C (fibre δ v y))
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (floor : β * Fintype.card Q ≤ mass f)
    (quiet : Silent δ v y f b (1-1/(2*(H+1:ℕ)*Fintype.card Q:ℝ)) e) :
    β^2 ≤ 16*C*Fintype.card Q*e^2 := by
  obtain ⟨I,_,t,a,x,h,zero,d,large⟩ := pay
  obtain ⟨u,c,g⟩ := drive sc nn floor large
  have pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  have len (i : I) : (u ++ t i).length ≤ (H+1)*Fintype.card Q := by
    rw [List.length_append,Nat.succ_mul]
    have := h i
    omega
  have l := pow_le_pow_left₀ (by positivity) (g.trans
    (invoice quiet (by omega : 1 ≤ H+1) pos len zero)) 2
  rw [mul_pow] at l
  have r := l.trans (mul_le_mul_of_nonneg_right d (sq_nonneg _))
  linarith only [r]

theorem small (δ : A → Q → Q) (v : List A) {Y : Finset Q}
    (h : Fintype.card Q ≤ K*Y.card) (p : 0 < Fintype.card Q) :
    ∃ y ∈ Y, (fibre δ v y).card ≤ K := by
  have budget : (∑ y ∈ Y, (fibre δ v y).card) ≤ Fintype.card Q := by
    unfold fibre
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_filter_le ..).trans (le_of_eq card_univ)
  by_contra! big
  have ne : Y.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (p.trans_le h))
  have m := sum_lt_sum_of_nonempty ne big
  rw [sum_const_nat (m:=K) (fun _ _ ↦ rfl),Nat.mul_comm] at m
  omega

#print axioms Exposes.price
#print axioms small

end SignalTest

end Cerny190
