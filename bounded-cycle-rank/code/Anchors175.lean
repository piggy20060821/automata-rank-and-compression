/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GapWitness175

/-!
# Independent choices of rigid destinations at a common cut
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

variable {H R : Finset (Finset Q)} {mark : Q → Finset Q}

/-- One selected target frame per point outside the retained set. -/
def choices (X Z : Finset Q) (mark : Q → Finset Q) : Finset (Finset Q) :=
  (X \ Z).image (fun x ↦ insert x (mark x))

omit [Fintype Q] in
theorem hit_frame (rigid : Rigid δ P) (size : #P = r)
    (ok : Watch δ r (insert x P) w) :
    run δ w x ∈ go δ P w := by
  have small := ok (by exact card_insert_le .. |>.trans (by omega))
  have eq : go δ P w = go δ (insert x P) w :=
    eq_of_subset_of_card_le (go_mono δ (subset_insert ..) w)
      (small.trans (by rw [rigid w,size]))
  rw [eq]
  exact run_mem (mem_insert_self ..) _ _

omit [Fintype Q] in
theorem choose_frames (anchors : ∀ x ∈ X \ Z,
      mark x ⊆ Z ∧ #(mark x) = r ∧ Rigid δ (mark x))
    (ok : Solves (Watch δ r) (choices X Z mark) w) :
    go δ X w ⊆ go δ Z w ∧
      ∀ x ∈ X \ Z, run δ w x ∈ go δ (mark x) w := by
  have pick (x) (hx : x ∈ X \ Z) : run δ w x ∈ go δ (mark x) w := by
    obtain ⟨_,sz,rigid⟩ := anchors x hx
    exact hit_frame rigid sz (ok _ (mem_image.mpr ⟨x,hx,rfl⟩))
  refine ⟨?_,pick⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
  by_cases inn : x ∈ Z
  · exact run_mem inn _ _
  · have h := mem_sdiff.mpr ⟨hx,inn⟩
    exact go_mono δ (anchors x h).1 w (pick x h)

omit [Fintype Q] in
theorem anchors_suffice (part : ∀ U ∈ H, U ∈ R ∨ U ⊆ X)
    (anchors : ∀ x ∈ X \ Z, mark x ⊆ Z ∧ #(mark x) = r ∧ Rigid δ (mark x))
    (sz : #Z = r+1) (ok : Solves (Watch δ r) (R ∪ choices X Z mark) w)
    (hit : Watch δ r Z w) : Solves (Watch δ r) H w := by
  intro U hu small
  rcases part U hu with old|within
  · exact ok U (mem_union_left _ old) small
  have req : Solves (Watch δ r) (choices X Z mark) w :=
    fun V hv ↦ ok V (mem_union_right _ hv)
  have sub := (choose_frames anchors req).1
  exact (card_le_card ((go_mono δ within w).trans sub)).trans (hit sz.le)

/-- Each point not in Z can be assigned any rigid r-point subset of Z.
One word performs all those assignments. Z then stays injective at every
continuation of length strictly less than the selected price. -/
theorem anchored_cut (possible : ∃ w, #(out δ w) ≤ r)
    (top : Quote (Watch δ r) s c H) (pc : 0 < c)
    (part : ∀ U ∈ H, U ∈ R ∨ U ⊆ X) (size : #R + #X ≤ #H + r)
    (sub : Z ⊆ X) (sz : #Z = r+1) (anchors : ∀ x ∈ X \ Z,
      mark x ⊆ Z ∧ #(mark x) = r ∧ Rigid δ (mark x)) :
    ∃ w : List A, (w.length : ℝ) + c ≤ fee (Watch δ r) H ∧
      (∀ u v : List A, (u.length : ℝ) + v.length < c →
        ¬ Solves (Watch δ r) H (u ++ w ++ v)) ∧
      (∀ v : List A, (v.length : ℝ) < c →
        Solves (Watch δ r) R (w ++ v) ∧
        go δ X (w ++ v) = go δ Z (w ++ v) ∧ #(go δ Z (w ++ v)) = r+1 ∧
        ∀ x ∈ X \ Z, run δ (w ++ v) x ∈ go δ (mark x) (w ++ v)) := by
  have law := watch_local possible
  have less : #(R ∪ choices X Z mark) < #H := by
    have ub : #(choices X Z mark) ≤ #X - #Z :=
      card_image_le.trans (card_sdiff_of_subset sub).le
    have bound := card_union_le R (choices X Z mark)
    have low := card_le_card sub
    omega
  obtain ⟨w,done,_,paid,both,miss⟩ := top.witness law pc less Z
    (fun _ ↦ anchors_suffice part anchors sz)
  refine ⟨w,paid,both,fun v hv ↦ ?_⟩
  have allok : Solves (Watch δ r) (R ∪ choices X Z mark) (w ++ v) :=
    fun i hi ↦ law.persists i w v (done i hi)
  have req : Solves (Watch δ r) (choices X Z mark) (w ++ v) :=
    fun U hU ↦ allok U (mem_union_right _ hU)
  obtain ⟨contained,points⟩ := choose_frames anchors req
  refine ⟨fun U hU ↦ allok U (mem_union_left _ hU),
    Subset.antisymm contained (go_mono δ sub _),?_,points⟩
  have ne := miss v hv
  have up := go_le δ Z (w ++ v)
  unfold Watch at ne
  omega

#print axioms anchored_cut

end Cerny175.Requests
