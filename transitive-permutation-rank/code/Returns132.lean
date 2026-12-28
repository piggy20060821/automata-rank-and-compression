/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Minimum106

/-!
# Returns to a transitive part and the minimum images it contains
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

def Fits (δ : A → Q → Q) (C : Finset Q) (w : List A) : Prop :=
  go δ C w ⊆ C

theorem Fits.run (h : Fits δ C w) (hx : x ∈ C) : run δ w x ∈ C :=
  h (run_mem hx δ w)

theorem fits_nil (δ : A → Q → Q) (C : Finset Q) : Fits δ C [] := by simp [Fits]

theorem Fits.cat (hu : Fits δ C u) (hv : Fits δ C v) : Fits δ C (u++v) := by
  unfold Fits
  rw [go_append]
  exact (go_mono δ hu v).trans hv

def Spin (δ : A → Q → Q) (C : Finset Q) (w : List A) : Prop :=
  ∀ a ∈ w, go δ C [a] = C

theorem Spin.onto (s : Spin δ C w) : go δ C w = C := by
  induction w with
  | nil => simp
  | cons a v ih =>
    change go δ C ([a]++v) = C
    rw [go_append,s _ (by simp)]
    exact ih fun b hb ↦ s b (List.mem_cons_of_mem _ hb)

theorem Spin.fits (s : Spin δ C w) : Fits δ C w := s.onto.subset

theorem Spin.inj (s : Spin δ C w) : Set.InjOn (run δ w) ↑C :=
  go_inj (le_of_eq (congrArg Finset.card s.onto.symm))

variable [Fintype Q]

structure Hub (δ : A → Q → Q) (C : Finset Q) (r : ℕ) : Prop where
  mn : Minimum δ r
  ne : C.Nonempty
  entry : ∃ t, out δ t = C
  move : ∀ x ∈ C, ∀ y ∈ C, ∃ w, Spin δ C w ∧ run δ w x = y

def fleet (δ : A → Q → Q) (C : Finset Q) (r : ℕ) : Finset (Finset Q) := by
  classical
  exact C.powerset.filter (IsMin δ r)

theorem in_fleet : I ∈ fleet δ C r ↔ I ⊆ C ∧ IsMin δ r I := by
  classical
  simp [fleet]

theorem sail (h : I ∈ fleet δ C r) (M : Minimum δ r) (a : Fits δ C w) :
    go δ I w ∈ fleet δ C r :=
  in_fleet.mpr ⟨(go_mono δ (in_fleet.mp h).1 w).trans a,M.steps (in_fleet.mp h).2 w⟩

omit [Fintype Q] in
theorem restore (s : Spin δ C w) (hi : I ⊆ C) (hj : J ⊆ C)
    (e : go δ I w = go δ J w) : I = J := by
  have one {U V : Finset Q} (hu : U ⊆ C) (hv : V ⊆ C)
      (same : go δ U w = go δ V w) : U ⊆ V := by
    intro a ha
    have q := run_mem ha δ w
    rw [same] at q
    obtain ⟨b,hb,f⟩ := mem_go.mp q
    rwa [s.inj (hv hb) (hu ha) f] at hb
  exact Subset.antisymm (one hi hj e) (one hj hi e.symm)

def guests (δ : A → Q → Q) (C : Finset Q) (r : ℕ) (x : Q) : Finset (Finset Q) :=
  (fleet δ C r).filter (fun I ↦ x ∈ I)

theorem in_guests : I ∈ guests δ C r x ↔ I ∈ fleet δ C r ∧ x ∈ I := mem_filter

namespace Hub

variable (H : Hub δ C r)
include H

theorem floor (w : List A) : r ≤ (go δ C w).card := by
  obtain ⟨t,e⟩ := H.entry
  simpa only [out_append,e] using H.mn.lower (t++w)

theorem pos : 0 < r := by
  obtain ⟨w,e⟩ := H.mn.hit
  obtain ⟨x,_⟩ := H.ne
  exact e ▸ card_pos.mpr (show (out δ w).Nonempty from ⟨_,run_mem (mem_univ x) δ w⟩)

theorem dock (hf : (out δ f).card = r) : go δ C f = out δ f :=
  eq_of_subset_of_card_le (go_sub ..) (hf.le.trans (H.floor f))

theorem available : (fleet δ C r).Nonempty := by
  obtain ⟨t,e⟩ := H.entry
  obtain ⟨I,h⟩ := H.mn.existsSet
  exact ⟨_,in_fleet.mpr ⟨(go_sub δ I t).trans e.subset,H.mn.steps h t⟩⟩

theorem visit (hx : x ∈ C) : (guests δ C r x).Nonempty := by
  obtain ⟨I,hI⟩ := H.available
  obtain ⟨y,hy⟩ := card_pos.mp (H.pos.trans_eq (in_fleet.mp hI).2.1.symm)
  obtain ⟨u,s,e⟩ := H.move y ((in_fleet.mp hI).1 hy) x hx
  exact ⟨_,in_guests.mpr ⟨sail hI H.mn s.fits,e ▸ run_mem hy δ u⟩⟩

theorem ferry (hx : x ∈ C) (hy : y ∈ C) :
    (guests δ C r x).card ≤ (guests δ C r y).card := by
  obtain ⟨w,s,e⟩ := H.move x hx y hy
  apply card_le_card_of_injOn (fun I ↦ go δ I w)
  · intro I h
    obtain ⟨a,b⟩ := in_guests.mp h
    exact in_guests.mpr ⟨sail a H.mn s.fits,e ▸ run_mem b δ w⟩
  intro I hi J hj eq
  exact restore s (in_fleet.mp (in_guests.mp hi).1).1 (in_fleet.mp (in_guests.mp hj).1).1 eq

theorem equal_guests (hx : x ∈ C) (hy : y ∈ C) :
    (guests δ C r x).card = (guests δ C r y).card :=
  le_antisymm (H.ferry hx hy) (H.ferry hy hx)

end Hub

end Cerny132
