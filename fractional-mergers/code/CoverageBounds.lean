/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ScoreTail
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Two simultaneous guarantees on the proportion of successful seeds
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {p t ε : ℝ} {k : ℕ}
  {g : V → V → V}

theorem indicator_le {P : Prop} (nn : 0 ≤ t) (ok : P → 1 ≤ t) : mark P ≤ t := by
  unfold mark
  split
  next h => exact ok h
  exact nn

theorem union_bound {I : Type*} (hp : Coin p) (s : Finset I)
    (E : Finset V → Prop) (F : I → Finset V → Prop)
    (fail : ∀ A, E A → ∃ i ∈ s, F i A)
    (bound : ∀ i ∈ s, average p (fun A ↦ mark (F i A)) ≤ t) :
    average p (fun A ↦ mark (E A)) ≤ s.card * t := by
  have point (A) : mark (E A) ≤ ∑ i ∈ s, mark (F i A) := by
    apply indicator_le (sum_nonneg fun i _ ↦ mark_nn _)
    intro e
    obtain ⟨i,hi,yes⟩ := fail A e
    have h := single_le_sum (f:=fun j ↦ mark (F j A)) (fun j _ ↦ mark_nn _) hi
    simpa [mark,yes] using h
  refine (avg_le hp point).trans ?_
  rw [avg_sum p s (fun i A ↦ mark (F i A)),← nsmul_eq_mul,← sum_const]
  exact sum_le_sum bound

theorem fixed_fail (hp : Coin p) (row : ∀ x, Function.Bijective (g x))
    (hk : 1 ≤ k) (ep : 0 < ε) (eu : ε ≤ 1) :
    average p (fun A ↦ mark (¬ Covers g A k (p^k-ε))) ≤
      (Fintype.card V:ℝ)^k * Real.exp (-(ε^2/(4*(k:ℝ)^2))*Fintype.card V) := by
  refine le_trans (union_bound hp (univ.powersetCard k) _
    (fun X A ↦ score g X A < (p^k-ε)*Fintype.card V)
    ?_ (t:=Real.exp (-(ε^2/(4*(k:ℝ)^2))*Fintype.card V)) ?_) ?_
  · intro A fail
    unfold Covers at fail
    push Not at fail
    obtain ⟨X,hx,hit⟩ := fail
    exact ⟨X,mem_powersetCard.mpr ⟨subset_univ _,hx⟩,hit⟩
  · intro X hx
    have change := score_changes row X
    have mean := score_mean hp g X
    rw [(mem_powersetCard.mp hx).2] at change mean
    exact change.lower_tail hp (by exact_mod_cast hk) ep eu mean
  rw [card_powersetCard,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _) (Real.exp_pos _).le

def holes (A : Finset V) : ℝ := ∑ x : V, mark (x ∉ A)

theorem expected_holes (p : ℝ) :
    average (V:=V) p holes = (1-p)*Fintype.card V := by
  unfold holes
  rw [avg_sum p univ (fun x A ↦ mark (x ∉ A))]
  simp only [complement p (fun A ↦ _ ∈ A),count_present,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem misses (row : ∀ x, Function.Bijective (g x)) (X A : Finset V) :
    (Fintype.card V:ℝ) - score g X A ≤ X.card * holes A := by
  have point (u) : 1 - (if ∀ x ∈ X, g x u ∈ A then (1:ℝ) else 0) ≤
      ∑ x ∈ X, mark (g x u ∉ A) := by
    split
    · rw [sub_self]
      exact sum_nonneg fun x _ ↦ mark_nn _
    next no =>
      push Not at no
      obtain ⟨x,hx,h⟩ := no
      have l := single_le_sum (f:=fun x ↦ mark (g x u ∉ A)) (fun x _ ↦ mark_nn _) hx
      simpa [mark,h] using l
  have e := sum_le_sum (s:=univ) (fun u _ ↦ point u)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm] at e
  refine e.trans_eq ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl (fun x _ ↦ Equiv.sum_comp (Equiv.ofBijective _ (row x))
    (fun y ↦ mark (y ∉ A)))

theorem growing_fail (hp : Coin p) (hu : p < 1) (vp : 0 < Fintype.card V)
    (row : ∀ x, Function.Bijective (g x)) (k : ℕ) :
    average p (fun A ↦ mark (¬ Covers g A k (1-2*k*(1-p)))) ≤ 1/2 := by
  have vp' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr vp
  have den : 0 < 2*(1-p)*(Fintype.card V:ℝ) := by positivity
  have point (A) : (2*(1-p)*(Fintype.card V:ℝ))*mark (¬ Covers g A k (1-2*k*(1-p))) ≤
      holes A := by
    unfold mark
    split
    next no =>
      rw [mul_one]
      unfold Covers at no
      push Not at no
      obtain ⟨X,hx,h⟩ := no
      have e := misses row X A
      rw [hx] at e
      by_contra! bad
      nlinarith only [h,e,mul_le_mul_of_nonneg_left bad.le (Nat.cast_nonneg k)]
    rw [mul_zero]
    exact sum_nonneg fun x _ ↦ mark_nn _
  have z := avg_le hp point
  rw [average,event_scale] at z
  rw [expected_holes] at z
  apply le_of_mul_le_mul_left _ den
  exact z.trans_eq (by ring)

end Binary
end Cerny195
