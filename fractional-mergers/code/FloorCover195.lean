/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TailRate195

/-!
# From simultaneous absorption tests to the true minimum rank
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

theorem Extra.apply_chain (M : Minimum δ r) (H : Extra δ r k p W) (hk : 1 ≤ k)
    {f : ℕ → ℝ} (empty : 0 ≤ f 0)
    (price : ∀ s t : ℕ, t < s → min k s ≤ s-t →
      f t + (s-t).choose (min k s) / (s.choose (min k s):ℝ) ≤ f s)
    (hp : IsMin δ r P) (ps : P ⊆ S) :
    ∃ v, (go δ S v).card = r ∧ (v.length:ℝ) ≤ f (S.card-r) * bill p W := by
  have nn := bill_nn H.1 W
  suffices ok : ∀ n, ∀ T R : Finset Q, T.card = n → IsMin δ r R → R ⊆ T →
      ∃ v, (go δ T v).card = r ∧ (v.length:ℝ) ≤ f (T.card-r) * bill p W from
    ok _ _ _ rfl hp ps
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T R eq hr sub
    have tr := hr.1.symm.trans_le (card_le_card sub)
    by_cases small : T.card = r
    · refine ⟨[],by rw [go_nil,small],?_⟩
      rw [small,Nat.sub_self,List.length_nil,Nat.cast_zero]
      exact mul_nonneg empty nn
    have lo : 0 < min k (T.card-r) := by omega
    obtain ⟨i,_,pj,fee⟩ := H.offer hr sub lo (min_le_left ..) (min_le_right ..)
    let D := go δ T (W i)
    let B := go δ R (W i)
    have md : IsMin δ r B := M.steps hr _
    have bd : B ⊆ D := go_mono δ sub _
    have le : r ≤ D.card := md.1.symm.trans_le (card_le_card bd)
    have lt : D.card < T.card := by change _ ≤ T.card - D.card at pj; omega
    obtain ⟨v,done,tail⟩ := ih D.card (lt.trans_eq eq) D B rfl md bd
    refine ⟨W i ++ v,by rw [go_append]; exact done,?_⟩
    rw [List.length_append,Nat.cast_add,add_comm]
    refine (add_le_add tail fee).trans ?_
    rw [← add_mul]
    have e : T.card-r-(D.card-r) = T.card-D.card := by omega
    have hs := price (T.card-r) (D.card-r) (by omega) (by rw [e]; exact pj)
    rw [e] at hs
    exact mul_le_mul_of_nonneg_right hs nn

theorem Extra.reach (M : Minimum δ r) (H : Extra δ r k p W) (hk : 1 ≤ k) :
    ∃ v, (out δ v).card = r ∧
      (v.length:ℝ) ≤ tailPrice k (Fintype.card Q-r) * bill p W := by
  obtain ⟨P,hp⟩ := M.existsSet
  have e := H.apply_chain M hk (f:=tailPrice k) (by simp [tailPrice])
    (fun _ _ ↦ tail_at hk) hp (subset_univ _)
  rw [card_univ] at e
  exact e

#print axioms Extra.reach

end Play

end Cerny195
