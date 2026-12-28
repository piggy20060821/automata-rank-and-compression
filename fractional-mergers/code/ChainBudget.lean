/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import StepLedger

/-!
# Transforming an actual joint cover into a word with an integer-scale budget
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Play

open Finset Cerny104 Cerny105
open scoped Classical

open Cerny106

variable {Q A I : Type*} [Fintype Q] [DecidableEq Q] [Fintype I]
    {δ : A → Q → Q} {p : I → ℝ} {W : I → List A} {r k : ℕ}

/-- For all feasible finite covers, the number of states in excess of a
minimum image supplies the initial budget. The returned word uses only
letters of the original action. -/
theorem Extra.budget (M : Minimum δ r) (H : Extra δ r k p W) (hk : 1 ≤ k)
    (R : ℝ) (large : r < Fintype.card Q) :
    ∃ v, (out δ v).card = r ∧ Budget k (Fintype.card Q-r) R (bill p W) v.length := by
  have bn := bill_nn H.1 W
  suffices step : ∀ n, ∀ T P : Finset Q, T.card = n → IsMin δ r P → P ⊆ T →
      r < T.card → ∃ v, (go δ T v).card = r ∧ Budget k (T.card-r) R (bill p W) v.length by
    obtain ⟨P,hp⟩ := M.existsSet
    have e := step _ univ P rfl hp (subset_univ _) (by rwa [card_univ])
    rw [card_univ] at e
    exact e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T P eq hp sub lt
    have lo : 0 < min k (T.card-r) := by omega
    obtain ⟨i,_,pj,fee⟩ := H.offer hp sub lo (min_le_left ..) (min_le_right ..)
    let D := go δ T (W i)
    let B := go δ P (W i)
    have md : IsMin δ r B := M.steps hp _
    have bd : B ⊆ D := go_mono δ sub _
    have le : r ≤ D.card := md.1.symm.trans_le (card_le_card bd)
    change min k (T.card-r) ≤ T.card - D.card at pj
    have dl : D.card < T.card := by omega
    have replace : T.card-D.card = T.card-r-(D.card-r) := by omega
    rcases le.eq_or_lt with e|e
    · refine ⟨W i,e.symm,Budget.stop (by omega) bn ?_⟩
      change ((W i).length:ℝ) ≤ (↑((T.card-D.card).choose _) / _) * _ at fee
      rw [← e,div_self (Nat.cast_pos.mpr (Nat.choose_pos (min_le_right ..))).ne',one_mul] at fee
      exact fee
    obtain ⟨v,done,tail⟩ := ih D.card (dl.trans_eq eq) D B rfl md bd e
    refine ⟨W i ++ v,by rw [go_append]; exact done,?_⟩
    rw [List.length_append,Nat.cast_add]
    refine tail.prepend (by omega) (by omega) bn (fee.trans ?_)
    apply mul_le_mul_of_nonneg_right _ bn
    have z := sample_decay (t:=D.card-r) (s:=T.card-r) (k:=k)
      (by omega) (by omega) (by omega)
    rw [← replace] at z
    exact z

theorem Joint.budget (H : Joint δ (k+1) p W) (hk : 1 ≤ k)
    (kn : k+1 ≤ Fintype.card Q) (R : ℝ) :
    ∃ v, (out δ v).card = 1 ∧ Budget k (Fintype.card Q-1) R (bill p W) v.length := by
  obtain ⟨u,e,_⟩ := H.reset (by omega) kn
  have pos : 0 < Fintype.card Q := by omega
  have M : Minimum δ 1 :=
    ⟨fun w ↦ card_pos.mpr ((card_pos.mp (show 0 < (univ : Finset Q).card by
      rwa [card_univ])).image _),u,e⟩
  exact H.asExtra.budget M hk R (by omega)

#print axioms Joint.budget

end Play
end Cerny195
