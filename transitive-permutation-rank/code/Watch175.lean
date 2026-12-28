/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Quote175

/-!
# Rank requests in the original action and an exact small family certifying the minimum
-/

@[expose] public section

noncomputable section

namespace Cerny175.Requests

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173
open scoped Classical

universe uQ uI
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t a b c d p h σ θ ε : ℝ} {k j n J D r : ℕ}
    {I : Type uI} [Fintype I] {L : I → List A → Prop} {F G C : Finset I}

/-- Indices of size above r+1 are unused and count as already solved. Sets of
size at most r are automatically solved. Only exact (r+1)-sets can be active. -/
def Watch (δ : A → Q → Q) (r : ℕ) (X : Finset Q) (w : List A) : Prop :=
  #X ≤ r+1 → #(go δ X w) ≤ r

theorem watch_local (possible : ∃ w, #(out δ w) ≤ r) :
    Local (Watch δ r) (pairs (Fintype.card Q)) where
  persists X u v h hx := by
    rw [go_append]
    exact (go_le ..).trans (h hx)
  short X u := by
    by_cases h : Watch δ r X u
    · exact ⟨[],Nat.zero_le _,by simpa using h⟩
    unfold Watch at h
    push Not at h
    obtain ⟨v,hv,drop⟩ := cheap (possible_drop possible h.2)
    refine ⟨v,hv,fun _ ↦ ?_⟩
    rw [go_append]
    have up := go_le δ X u
    omega

/-- One request per point outside a minimum image. -/
def catalog (P : Finset Q) : Finset (Finset Q) :=
  (univ \ P).image (fun x ↦ insert x P)

theorem catalog_count (P : Finset Q) :
    #(catalog P) ≤ Fintype.card Q - #P := by
  refine card_image_le.trans ?_
  rw [card_sdiff_of_subset (subset_univ _),card_univ]

theorem catalog_iff (rigid : Rigid δ P) (w : List A) :
    Solves (Watch δ #P) (catalog P) w ↔ #(out δ w) ≤ #P := by
  refine ⟨fun hw ↦ ?_,fun hw X _ _ ↦ (card_le_card (go_sub ..)).trans hw⟩
  have sub : out δ w ⊆ go δ P w := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_go.mp hy
    by_cases hx : x ∈ P
    · exact run_mem hx _ _
    have mem : insert x P ∈ catalog P := mem_image.mpr
      ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have up := hw (insert x P) mem (by rw [card_insert_of_notMem hx])
    have same : go δ P w = go δ (insert x P) w :=
      eq_of_subset_of_card_le (go_mono δ (subset_insert ..) w) (up.trans (rigid w).ge)
    rw [same]
    exact run_mem (mem_insert_self ..) _ _
  exact (card_le_card sub).trans (rigid w).le

theorem catalog_cost (hv : Bottom δ v) (short : ∀ w, #(out δ w) ≤ #(out δ v) → v.length ≤ w.length) :
    fee (Watch δ #(out δ v)) (catalog (out δ v)) = v.length := by
  have rigid : Rigid δ (out δ v) := by
    intro w
    refine le_antisymm (go_le ..) ?_
    rw [← out_append]
    exact hv _
  have localLaw := watch_local (δ := δ) (r := #(out δ v)) ⟨v,le_rfl⟩
  obtain ⟨w,hw,he⟩ := localLaw.find (catalog (out δ v))
  exact le_antisymm ((catalog_iff rigid v).mpr le_rfl).pays
    (he ▸ (Nat.cast_le.mpr (short w ((catalog_iff rigid w).mp hw)) :
      (v.length : ℝ) ≤ w.length))

variable {g : ℕ → ℝ}

/-- A maximum-ratio family of simultaneous rank requests. Parameters refer to
the original state count, and not to the size of the family of all tests. -/
theorem rank_window (hv : Bottom δ v)
    (short : ∀ w, #(out δ w) ≤ #(out δ v) → v.length ≤ w.length)
    (pos : ∀ i, 0 < g i) (sep : ∀ i, 2*g (i+1) ≤ g i)
    (pa : 0 < a) (pe : 0 < ε) (se : ε ≤ 1/2)
    (start : a * (g 0 + (Fintype.card Q - #(out δ v) : ℕ)) ≤ v.length)
    (cap : (pairs (Fintype.card Q) : ℝ) < (1+ε)^J * a) :
    ∃ i < J, ∃ (G : Finset (Finset Q)) (d : ℝ),
       Quote (Watch δ #(out δ v)) (g i) d G ∧ Hard (Watch δ #(out δ v)) G d ∧
       a ≤ d ∧ g i ≤ 4*ε*#G ∧
       ∀ B, fee (Watch δ #(out δ v)) B ≤ (1+ε)*d*(g (i+1) + #B) := by
  have localLaw := watch_local (δ := δ) (r := #(out δ v)) ⟨v,le_rfl⟩
  refine select (F := catalog (out δ v)) localLaw pos sep pa pe se ?_ cap
  rw [catalog_cost hv short]
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Nat.cast_le.mpr (catalog_count _)) _) pa.le) start

#print axioms catalog_iff
#print axioms rank_window

end Cerny175.Requests
