/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Growth174

/-!
# Assembling separated pieces of a short-walk graph
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset
open scoped Classical
universe u
variable {V : Type u} {R : V → V → Prop} {x y z : V} {a b i j h n m d : ℕ} {P S T U : Finset V}
variable {α : ℝ} {w : V → ℝ}

theorem ball_mono : ball R P x i ⊆ ball R P x (i+1) := by
  intro y hy
  obtain ⟨h1,j,hj,h2⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h1,j,by omega,h2⟩

theorem sep (hs : S ⊆ ball R P x i) (hu : U ⊆ P \ ball R P x (i+1)) :
    Disjoint S U := by
  exact disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (hu h2)).2 (ball_mono (hs h1))

theorem patch (s : Reversible R) (hs : S ⊆ ball R P x i)
    (hu : U ⊆ P \ ball R P x (i+1)) (qs : Quiet R S) (qu : Quiet R U) :
    Quiet R (S ∪ U) := by
  have he (y z : V) (hy : y ∈ S) (hz : z ∈ U) (e : R y z) : False := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp (hu hz)
    exact hn (ball_step (hs hy) hp e)
  intro y hy z hz e
  rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hz with hz | hz
  · exact qs hy hz e
  · exact he _ _ hy hz e
  · exact he _ _ hz hy (s e)
  · exact qu hy hz e

/-- A weighted odd-cycle transversal. The ratio refers to the retained weight. -/
theorem bipartite_mass (s : Reversible R) (g : Girth R h)
    (ha : 0 ≤ α) (hn : α^h*P.card < 1) (hw : ∀ y ∈ P, 0 ≤ w y) :
    ∃ S T : Finset V, S ⊆ P ∧ T ⊆ P ∧ Disjoint S T ∧ Quiet R S ∧ Quiet R T ∧
    α*(∑ y ∈ P, w y) ≤ (∑ y ∈ S, w y) + ∑ y ∈ T, w y := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hm : 0 < ∑ y ∈ P, w y
    · obtain ⟨x,hx,i,hi,hb⟩ := thin_shell R ha hn hw hm
      obtain ⟨S,T,hs,ht,hst,qs,qt,he⟩ := two_sides s g hi.le P x
      let C := ball R P x (i+1)
      have hc : C ⊆ P := ball_sub
      have hp : P \ C ⊆ P := sdiff_subset
      have hsub : P \ C ⊂ P := (ssubset_iff_of_subset hp).mpr
        ⟨x,hx,fun h' => (mem_sdiff.mp h').2 (in_ball hx)⟩
      have hn' : α^h*(P \ C).card < 1 := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hp)) (pow_nonneg ha _)) hn
      obtain ⟨U,W,hu,hv,huv,qu,qv,hm'⟩ := ih (P \ C) hsub hn' (fun y hy => hw _ (hp hy))
      refine ⟨S ∪ U, T ∪ W, union_subset (hs.trans ball_sub) (hu.trans hp),
        union_subset (ht.trans ball_sub) (hv.trans hp), ?_, patch s hs hu qs qu,
        patch s ht hv qt qv, ?_⟩
      · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hst,sep hs hv⟩,
          disjoint_union_right.mpr ⟨(sep ht hu).symm,huv⟩⟩
      · rw [sum_union (sep hs hu),sum_union (sep ht hv)]
        rw [← he, sum_union hst] at hb
        change α * (∑ y ∈ C, w y) ≤ _ at hb
        rw [← sum_sdiff hc, mul_add]
        linarith
    · refine ⟨∅,∅,empty_subset _,empty_subset _,disjoint_empty_left _,?_,?_,?_⟩
      · intro x h'
        simp at h'
      · intro x h'
        simp at h'
      · simpa using mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hm)

end Cerny174
