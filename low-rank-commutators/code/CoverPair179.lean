/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoLabels179

/-!
# A pair of compulsory atoms can each suppress all mass in its own merging sets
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

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny178.Peak

variable {Y₀ : Finset Q}

theorem Focus.near_menu (a : Focus δ w g i H X η)
    (hj : j ∈ U) (joins : Joins δ M H U j) (large : X ≤ g j+e) :
    ∑ z ∈ U.erase j, g z ≤ M*(η+e) := by
  obtain ⟨r,cost,b⟩ := joins.share hj a.nn
  have h := (shared_add a.nn hj δ r).trans (a.low r cost _)
  exact b.trans (mul_le_mul_of_nonneg_left (by linarith only [h,large]) (Nat.cast_nonneg _))

def PairCover (δ : A → Q → Q) (M H : ℕ) (B S : Finset Q) (i j : Q) :=
  ∃ U V : Finset Q, i ∈ U ∧ j ∈ V ∧ Joins δ M H U i ∧ Joins δ M H V j ∧
    B \ S ⊆ U.erase i ∪ V.erase j

theorem PairCover.bound (c : PairCover δ M H (B ∩ out δ w) S i j)
    (a : Focus δ w g i H X η) (large : X ≤ g j+e) :
    ∑ z ∈ B \ S, g z ≤ M*η + M*(η+e) := by
  obtain ⟨U,V,hi,hj,left,right,sub⟩ := c
  have bound : (∑ z ∈ (B ∩ out δ w) \ S, g z) = ∑ z ∈ B \ S, g z := by
    refine sum_subset (sdiff_subset_sdiff inter_subset_left (Subset.refl _)) ?_
    intro z hz no
    apply a.supp
    intro mem
    obtain ⟨a,b⟩ := mem_sdiff.mp hz
    exact no (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,mem⟩,b⟩)
  rw [← bound]
  calc
    _ ≤ ∑ z ∈ U.erase i ∪ V.erase j, g z :=
      sum_le_sum_of_subset_of_nonneg sub (fun z _ _ ↦ a.nn z)
    _ ≤ (∑ z ∈ U.erase i, g z) + ∑ z ∈ V.erase j, g z := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun z _ ↦ a.nn z)
    _ ≤ _ := add_le_add (a.menu hi left) (a.near_menu hj right large)

#print axioms PairCover.bound

end Cerny179.Priced
