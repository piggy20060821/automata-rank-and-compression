/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pressure116

/-!
# Removing representatives of a prescribed set in succession
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {P D : Finset Q} {z₀ : List A} {p : ℕ → ℕ} {a c : ℕ}

/-- Strong connectivity and synchronization are needed only to be able to
select a terminal state here. -/
def AllTargets (δ : A → Q → Q) := ∀ x : Q, ∃ w : List A, ∀ y, run δ w y = x

omit [DecidableEq Q] [Fintype Q] in
theorem all_targets (sc : TransitiveAction δ)
    (reset : ∃ v : List A, ∃ p, ∀ x, run δ v x = p) : AllTargets δ := by
  intro x
  obtain ⟨v,p,q⟩ := reset
  obtain ⟨u,h⟩ := sc p x
  exact ⟨v++u,fun y ↦ by rw [run_cat,Function.comp_apply,q,h]⟩

theorem AllTargets.avoid (M : AllTargets δ) (v : List A) (sub : P.card < (out δ v).card) :
    ∃ w, Disjoint P (out δ (w++v)) := by
  obtain ⟨x,mx,no⟩ := not_subset.mp (show ¬out δ v ⊆ P from
    fun h ↦ (not_le_of_gt sub) (card_le_card h))
  obtain ⟨p,_,rfl⟩ := mem_go.mp mx
  obtain ⟨u,z⟩ := M p
  refine ⟨u,disjoint_left.mpr ?_⟩
  intro y h my
  obtain ⟨q,_,rfl⟩ := mem_go.mp my
  rw [run_cat,Function.comp_apply,z] at h
  exact no h

def Room (δ : A → Q → Q) (b t c : ℕ) :=
  ∃ p : List A, p.length ≤ c ∧ b < (out δ p).card ∧ Hard δ (out δ p) t

/-- A hard image pays for removing one more actual member of S from the
current output. The omitted members remain omitted. -/
theorem Room.thin (R : Room δ b t c) (M : AllTargets δ)
    (small : (out δ v ∩ S).card ≤ b) (some : 0 < (out δ v ∩ S).card)
    (budget : Fintype.card Q - (out δ v ∩ S).card + v.length ≤ t) :
    ∃ w : List A, w.length ≤ c + (Fintype.card Q - (out δ v ∩ S).card) ∧
      (out δ (w++v) ∩ S).card < (out δ v ∩ S).card := by
  obtain ⟨p,d,big,hard⟩ := R
  let T := out δ v ∩ S
  have same : (go δ (out δ p) v).card = (out δ p).card :=
    hard_iff.mp hard v (by omega)
  have lt : T.card < (out δ v).card :=
    (small.trans_lt big).trans_le (same ▸ card_le_card (go_sub δ (out δ p) v))
  obtain ⟨u,cost,h⟩ := projected (M.avoid v lt) (card_pos.mp some) (out δ p)
  have price : (u++v).length ≤ t := by
    rw [List.length_append]
    unfold T at cost
    omega
  have miss : ¬ T ⊆ go δ (out δ p) (u++v) := h.resolve_right
    (not_lt_of_ge (hard_iff.mp hard _ price).ge)
  refine ⟨p++u,?_,card_lt_card ⟨?_,?_⟩⟩
  · rw [List.length_append]
    unfold T at cost
    omega
  · rw [out_append]
    exact inter_subset_inter_right (go_sub ..)
  intro cover
  apply miss
  rw [← out_append,← List.append_assoc]
  exact cover.trans inter_subset_left

/-- This form bounds the size of S still present after the new prefix.
It works also if some of the desired savings have already occurred. -/
theorem Room.step (R : Room δ (k+1) t c) (M : AllTargets δ)
    (count : (out δ v ∩ S).card ≤ k+1)
    (d : v.length ≤ l) (ok : Fintype.card Q - (k+1) + l ≤ t) :
    ∃ y : List A, y.length ≤ l + c + (Fintype.card Q - (k+1)) ∧
      (out δ y ∩ S).card ≤ k := by
  by_cases done : (out δ v ∩ S).card ≤ k
  · exact ⟨v,by omega,done⟩
  obtain ⟨u,p,h⟩ := R.thin M count (by omega) (by omega)
  exact ⟨u++v,by rw [List.length_append]; omega,by omega⟩

end Cerny116
