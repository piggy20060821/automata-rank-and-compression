/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Physical104

/-!
# Real ranks after a partly or fully paid level
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}

namespace Family

variable {F : Family Q} {s h : ℕ} {E : Finset Q} {u v : List A}

/-- The current suffix sends each smaller set to at most one point. -/
def Paid (F : Family Q) (δ : A → Q → Q) (s : ℕ) (u : List A) :=
  ∀ X ∈ F.below s, (X.image (run δ u)).card ≤ 1

theorem Paid.bounds (p : F.Paid δ s u) (E : Finset Q) :
    (E.image (run δ u)).card ≤ F.charge s E := by
  apply count_factor
  intro x _ y _ eq
  apply box_value _ _ eq
  intro C hc a ha b hb
  exact card_le_one.mp (p C hc) _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb)

theorem Paid.size (p : F.Paid δ s u) : rk δ u ≤ F.level s := p.bounds univ

theorem Paid.base (F : Family Q) (δ : A → Q → Q) : F.Paid δ 0 [] := by
  intro X hx
  simp at hx

theorem Paid.fate (p : F.Paid δ s u) (cl : F.Stable δ) (gap : F.Gap h)
    (hh : 3 ≤ h) (hx : E ∈ F.below (s+1)) (v : List A) :
    (E.image (run δ (v++u))).card ≤ 1 ∨ E.image (run δ v) ∈ F.leftSites δ h s v := by
  obtain ⟨he,sz⟩ := mem_below.mp hx
  by_cases liveE : E.image (run δ v) ∈ F.sites h s
  · have t : E ∈ F.sites h s := by
      by_contra no
      exact cl.leaves he (by omega) no _ liveE
    exact Or.inr (mem_inter.mpr ⟨mem_image.mpr ⟨E,t,act_run _ _ _⟩,liveE⟩)
  left
  have bill : F.charge s (E.image (run δ v)) < h := by
    have ok := cl.words v he
    have c : (E.image (run δ v)).card ≤ E.card := card_image_le
    by_cases z : (E.image (run δ v)).card < s
    · have b := under (F := F) (mem_below.mpr ⟨ok,z⟩)
      omega
    exact lt_of_not_ge (fun t ↦ liveE (mem_sites.mpr ⟨ok,by omega,t⟩))
  have small := lt_of_le_of_lt (p.bounds _) bill
  rw [image_image,← run_cat] at small
  exact (gap _ (cl.words _ he)).resolve_right small.not_ge

theorem Paid.finish (p : F.Paid δ s u) (cl : F.Stable δ) (gap : F.Gap h)
    (hh : 3 ≤ h) (ne : (F.leftSites δ h s v).card = 0) :
    F.Paid δ (s+1) (v++u) := by
  intro X hx
  refine (p.fate cl gap hh hx v).resolve_right ?_
  simp [card_eq_zero.mp ne]

/-- A component of the next partition can meet only one component of the images
of occupied sites under the suffix. This is where duplicate outputs are counted once. -/
theorem Paid.rank_bound (p : F.Paid δ s u) (cl : F.Stable δ) (gap : F.Gap h)
    (hh : 3 ≤ h) (v : List A) :
    rk δ (v++u) ≤ F.level (s+1) +
      ∑ E ∈ F.leftSites δ h s v, (F.charge s E - 1) := by
  let B := F.leftSites δ h s v
  let g := fun X : Finset Q ↦ X.image (run δ u)
  let S := B.image g
  let Y := univ.image (run δ (v++u))
  have compat : ∀ E ∈ F.below (s+1), ∀ x ∈ E, ∀ y ∈ E,
      (box S ∘ run δ (v++u)) x = (box S ∘ run δ (v++u)) y := by
    intro D hd x hx y hy
    rcases p.fate cl gap hh hd v with a|b
    · exact congrArg (box S) (card_le_one.mp a _ (mem_image_of_mem _ hx)
        _ (mem_image_of_mem _ hy))
    have m : D.image (run δ (v++u)) ∈ S := by
      rw [run_cat,← image_image]
      exact mem_image_of_mem g b
    exact box_eq (.part m) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  have wid : width S Y ≤ F.level (s+1) := by
    unfold width Y
    rw [image_image]
    exact count_factor _ _ (fun _ _ _ _ e ↦ box_value _ compat e)
  have bill : Fintype.card Q ≤ parts S + ∑ E ∈ B, (F.charge s E - 1) :=
    pieces_cost B g (F.charge s) (fun E _ ↦ p.bounds E)
  have loss := loss_le S Y
  change Y.card ≤ F.level (s+1) + ∑ E ∈ B, (F.charge s E - 1)
  omega

theorem Paid.partial (p : F.Paid δ s u) (cl : F.Stable δ) (gap : F.Gap h)
    (hh : 3 ≤ h) {j : ℕ} (lim : (F.leftSites δ h s v).card + j ≤ (F.sites h s).card) :
    rk δ (v++u) + j*(h-1) ≤ F.level s := by
  have i := F.left_sub δ h s v
  have time : j ≤ (F.sites h s \ F.leftSites δ h s v).card := by
    rw [card_sdiff_of_subset i]
    omega
  have b := (Nat.mul_le_mul_right (h-1) time).trans (site_sum (F := F) sdiff_subset)
  have t := sum_sdiff (f := fun E ↦ F.charge s E - 1) i
  have q := F.joins s hh
  have z := p.rank_bound cl gap hh v
  omega

theorem step (p : F.Paid δ s u) (cl : F.Stable δ) (sync : Sync δ)
    (gap : F.Gap h) (hh : 3 ≤ h) :
    ∃ w : List A, w.length ≤ u.length + tri (F.sites h s).card ∧ F.Paid δ (s+1) w := by
  obtain ⟨v,hv,b⟩ := purchase cl sync hh (s := s) _ le_rfl
  exact ⟨v++u,by rw [List.length_append]; omega,p.finish cl gap hh (by omega)⟩

end Family

end Cerny104

