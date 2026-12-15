/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Slack114

/-!
# The ordered count on the actual image and the resulting physical discount
-/

@[expose] public section

noncomputable section

namespace Cerny114

open Finset Cerny104 Cerny105 Cerny110

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

private theorem plus_one {I : Finset ℕ} {f : ℕ → Prop} [DecidablePred f] (t : ℕ) :
    (I.filter f).card ≤ ((I.erase t).filter f).card+1 := by
  have sub : I.filter f ⊆ insert t ((I.erase t).filter f) := by
    intro i hi
    obtain ⟨mi,h⟩ := mem_filter.mp hi
    by_cases a : i=t
    · exact mem_insert.mpr (.inl a)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨a,mi⟩,h⟩))
  exact (card_le_card sub).trans (card_insert_le ..)

theorem Stable.colored (P : Stable δ v e) (G : Trail δ b L T' E)
    (sz : 0 < Fintype.card Q)
    (budget : ((out δ v).card-2*b)*((out δ v).card-b) +
      12*(e+1)*Fintype.card Q ≤ 2*d*d) :
    Colored E ((range L).filter (fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t)) (out δ v) d (2*(e+1)) := by
  let I := (range L).filter fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t
  have valid (i : ℕ) (hi : i ∈ I) : i<L := mem_range.mp (mem_filter.mp hi).1
  have inner (i : ℕ) (hi : i ∈ I) : E i ⊆ out δ v := (mem_filter.mp hi).2.1
  refine ⟨fun i hi ↦ G.pair _ (valid i hi),inner,
    fun i hi j hj ↦ G.simple (valid i hi) (valid j hj),?_⟩
  intro F sub ne
  let t := F.max' ne
  have mt : t ∈ F := F.max'_mem ne
  have it := sub mt
  have tl := valid t it
  have time : Calm δ v e t := (mem_filter.mp it).2.2
  let S := label δ v (T' t)
  have inc : E t ⊆ S := fun _ m ↦ label_mem (G.live t tl m) (inner _ it m)
  have past : F.erase t ⊆ range t := by
    intro j mj
    obtain ⟨ne',f⟩ := mem_erase.mp mj
    exact mem_range.mpr (lt_of_le_of_ne (le_max' F _ f) ne')
  have a := P.slack G tl time (inner _ it) past fun j h ↦ inner _ (sub (mem_erase.mp h).2)
  refine ⟨t,mt,S,label_sub ..,inc,?_,?_⟩
  · have add : (inside E F S).card ≤ (inside E (F.erase t) S).card + 1 := plus_one _
    change 2*(inside E (F.erase t) S).card ≤ _ at a
    have size : 1 ≤ (e+1)*Fintype.card Q := Nat.mul_pos (by omega) sz
    nlinarith
  intro z mz
  have add : (incident E F S z).card ≤ (incident E (F.erase t) S z).card + 1 := plus_one _
  have l := G.incident_le tl.le past S z
  have cap : (near δ S t z).card ≤ 2*e+1 := P.crowd (G.hard _ tl) time (inc mz)
  omega

/-- The true inside count, also charging the exceptional time indices. -/
theorem Stable.interior (P : Stable δ v e) (G : Trail δ b L T' E)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (target : ((out δ v).card-2*b)*((out δ v).card-b) ≤ 2*d*d) :
    ((range L).filter fun t ↦ E t ⊆ out δ v).card ≤
      (out δ v).card*d + 5*k*Fintype.card Q + width Q v * (j+1) := by
  have start : ((out δ v).card-2*b)*((out δ v).card-b) + 12*(e+1)*Fintype.card Q ≤
      2*(d+3*k)*(d+3*k) := by nlinarith
  have bound := (P.colored G sz start).bound
  have lose := calm_exceptions δ v enough L
  have incl : ((range L).filter fun t ↦ E t ⊆ out δ v) ⊆
      ((range L).filter fun t ↦ E t ⊆ out δ v ∧ Calm δ v e t) ∪
        ((range L).filter fun t ↦ ¬Calm δ v e t) := by
    intro t m
    obtain ⟨mt,sub⟩ := mem_filter.mp m
    by_cases a : Calm δ v e t
    · exact mem_union_left _ (mem_filter.mpr ⟨mt,sub,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mt,a⟩)
  have z := (card_le_card incl).trans (card_union_le ..)
  apply z.trans
  apply Nat.add_le_add _ lose
  apply bound.trans
  have m := Nat.mul_le_mul (show 3*k+2*(e+1) ≤ 5*k by omega) (card_le_univ (out δ v))
  nlinarith

theorem Stable.discount (P : Stable δ v e) (G : Trail δ b L T' E)
    (sz : 0 < Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1))
    (error : (e+1)*Fintype.card Q ≤ k*k) (ok : e+1 ≤ k)
    (big : 2 ≤ b) (station : b ≤ (out δ v).card)
    (target : ((out δ v).card-2*b)*((out δ v).card-b) ≤ 2*d*d) :
    L+((out δ v).card-b+2).choose 2 ≤ (Fintype.card Q-b+2).choose 2 +
      ((out δ v).card*d + 5*k*Fintype.card Q + width Q v * (j+1)) :=
  (G.discount big station).trans
    (Nat.add_le_add_left (P.interior G sz enough error ok target) _)

#print axioms Stable.discount

end Cerny114
