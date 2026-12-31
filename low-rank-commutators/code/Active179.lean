/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Extrapolate179

/-!
# Only the cycle lengths read by a terminal column are needed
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

def active (δ : A → Q → Q) (b : A) (s : List A) (y : Q) :=
  (univ.filter (fun z ↦ z ∈ periodicPts (δ b) ∧ run δ s z = y)).image (minimalPeriod (δ b))

theorem active_subset (δ : A → Q → Q) (b : A) (s : List A) (y : Q) :
    active δ b s y ⊆ periods (δ b) := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  exact mem_periods (mem_filter.mp hz).2.1

theorem active_card (δ : A → Q → Q) (b : A) (s : List A) (y : Q) :
    (active δ b s y).card ≤ (univ.filter (fun z ↦ run δ s z = y)).card := by
  apply card_image_le.trans
  apply card_le_card
  intro z m
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.2⟩

theorem active_width (δ : A → Q → Q) (b : A) (s : List A) (y : Q) :
    ∀ d ∈ active δ b s y, 0 < d ∧ d ≤ Fintype.card Q := by
  intro d m
  have h := active_subset δ b s y m
  exact ⟨positive_periods _ _ h, (single_le_sum (s:=periods (δ b)) (f:=fun i ↦ i)
    (fun _ _ ↦ Nat.zero_le _) h).trans (periods_sum _)⟩

def track (δ : A → Q → Q) (b : A) (s : List A) (y : Q) (g : Q → ℝ)
    (z : Q) (j : ℕ) := if run δ s ((δ b)^[j] (ret (δ b) z)) = y then g z else 0

theorem tracks (δ : A → Q → Q) (b : A) (s : List A) (y : Q) (g : Q → ℝ) :
    Tracks (active δ b s y) (track δ b s y g) := by
  intro z
  have hp := ret_periodic (δ b) z
  by_cases a : ∃ j, run δ s ((δ b)^[j] (ret (δ b) z)) = y
  · obtain ⟨j,hj⟩ := a
    right
    refine ⟨minimalPeriod (δ b) (ret (δ b) z),?_,?_⟩
    · have h := minimalPeriod_apply_iterate hp j
      have l := minimalPeriod_pos_of_mem_periodicPts hp
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,minimalPeriod_pos_iff_mem_periodicPts.mp
        (h.symm ▸ l),hj⟩,h⟩
    intro t
    unfold track
    rw [add_comm,iterate_add_apply,iterate_minimalPeriod]
  left
  exact fun t ↦ ite_eq_right (fun ht ↦ a ⟨t,ht⟩)

theorem tracks_initial (δ : A → Q → Q) (b : A) (s : List A) (y : Q) (g : Q → ℝ) :
    (∑ z, track δ b s y g z 0) = virtualAt δ (ret (δ b)) g s y := rfl

theorem tracks_late (δ : A → Q → Q) (b : A) (s : List A) (y : Q) (g : Q → ℝ)
    (j : ℕ) (late : Fintype.card Q ≤ j) :
    (∑ z, track δ b s y g z j) = act δ (List.replicate j b ++ s) g y := by
  rw [act_apply]
  apply sum_congr rfl
  intro z _
  have h : (δ b)^[j] (ret (δ b) z) = (δ b)^[j] z := by
    rw [← Nat.sub_add_cancel late, iterate_add_apply, iterate_add_apply, ret_early]
  unfold track
  rw [run_cat, comp_apply, reps, h]

#print axioms tracks
#print axioms tracks_late

end Cerny179.Priced
