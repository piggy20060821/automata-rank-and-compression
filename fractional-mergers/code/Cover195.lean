/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Invoice195

/-!
# A certificate of length for a quadratic or any other bound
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

def Chain (k : ℕ) (f : ℕ → ℝ) : Prop :=
  0 ≤ f 1 ∧ ∀ s t : ℕ, 0 < t → t < s → min k s ≤ s - t + 1 →
    f t + (s - t + 1).choose (min k s) / (s.choose (min k s) : ℝ) ≤ f s

theorem Joint.build (H : Joint δ k p W) (hk : 2 ≤ k)
    {f : ℕ → ℝ} (pay : Chain k f) (S : Finset Q) (pos : S.Nonempty) :
    ∃ v, (go δ S v).card = 1 ∧ (v.length:ℝ) ≤ f S.card * bill p W := by
  have nn := bill_nn H.1 W
  suffices ok : ∀ n, ∀ T : Finset Q, T.card = n → T.Nonempty →
        ∃ v, (go δ T v).card = 1 ∧ (v.length:ℝ) ≤ f T.card * bill p W from by
      exact ok _ _ rfl (by assumption)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T eq ht
    have tn := card_pos.mpr ht
    by_cases small : T.card = 1
    · refine ⟨[],by rw [go_nil,small],?_⟩
      rw [small,List.length_nil,Nat.cast_zero]
      exact mul_nonneg pay.1 nn
    have lo : 2 ≤ min k T.card := by omega
    obtain ⟨i,_,pj,fee⟩ := H.offer T lo (min_le_left ..) (min_le_right ..)
    let R := go δ T (W i)
    have le : min k T.card ≤ T.card - R.card + 1 := by
      by_contra! h
      exact pj.ne' (Nat.choose_eq_zero_of_lt h)
    have lt : R.card < T.card := by omega
    have rp : R.Nonempty := ht.image _
    obtain ⟨v,done,tail⟩ := ih R.card (lt.trans_eq eq) R rfl rp
    refine ⟨W i ++ v,by rw [go_append]; exact done,?_⟩
    rw [List.length_append,Nat.cast_add,add_comm]
    refine (add_le_add tail fee).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (pay.2 _ _ (card_pos.mpr rp) lt le) nn

#print axioms Joint.build

end Play

end Cerny195
