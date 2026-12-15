/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Components of a finite family and their inverse counting measure
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q : Type*} [DecidableEq Q]

/-- A singleton or a connected union of members. -/
inductive Piece (S : Finset (Finset Q)) : Finset Q → Prop
| point (x : Q) : Piece S {x}
| part {E} (hE : E ∈ S) : Piece S E
| glue {E F} (p : Piece S E) (q : Piece S F) (h : (E ∩ F).Nonempty) :
    Piece S (E ∪ F)

variable {S T : Finset (Finset Q)} {E F : Finset Q}

theorem Piece.mono (h : S ⊆ T) (p : Piece S E) : Piece T E := by
  induction p with
  | point x => exact .point x
  | part he => exact .part (h he)
  | glue _ _ hh u v => exact .glue u v hh

theorem Piece.eqOn {X : Type*} (f : Q → X)
    (h : ∀ D ∈ S, ∀ x ∈ D, ∀ y ∈ D, f x = f y) (p : Piece S E) :
    ∀ x ∈ E, ∀ y ∈ E, f x = f y := by
  induction p with
  | point x => simp
  | part he => exact h _ he
  | glue _ _ hh u v =>
    obtain ⟨z,hz⟩ := hh
    obtain ⟨hu,hv⟩ := mem_inter.mp hz
    intro x hx y hy
    apply Eq.trans (b := f z)
    · rcases mem_union.mp hx with a|b
      · exact u x a z hu
      · exact v x b z hv
    · rcases mem_union.mp hy with a|b
      · exact u z hu y a
      · exact v z hv y b

variable [Fintype Q]

open scoped Classical in
def box (S : Finset (Finset Q)) (x : Q) : Finset Q :=
  univ.filter (fun y ↦ ∃ C, Piece S C ∧ x ∈ C ∧ y ∈ C)

variable {x y : Q}

theorem mem_box : y ∈ box S x ↔ ∃ C, Piece S C ∧ x ∈ C ∧ y ∈ C := by
  classical
  simp [box]

@[simp] theorem mem_own_box (S : Finset (Finset Q)) (x : Q) : x ∈ box S x :=
  mem_box.mpr ⟨{x}, .point x, mem_singleton_self x, mem_singleton_self x⟩

theorem box_piece (S : Finset (Finset Q)) (x : Q) : Piece S (box S x) := by
  classical
  let L := (univ : Finset (Finset Q)).filter (fun C ↦ Piece S C ∧ x ∈ C)
  have l : L.Nonempty :=
    ⟨{x},mem_filter.mpr ⟨mem_univ _, .point x, mem_singleton_self x⟩⟩
  obtain ⟨C,hC,top⟩ := exists_max_image L card l
  obtain ⟨p,hx⟩ := (mem_filter.mp hC).2
  suffices C = box S x by rwa [← this]
  apply Subset.antisymm
  · intro y hy
    exact mem_box.mpr ⟨C,p,hx,hy⟩
  intro y hy
  obtain ⟨D,q,hxd,hyd⟩ := mem_box.mp hy
  have j := p.glue q ⟨x,mem_inter.mpr ⟨hx,hxd⟩⟩
  have lim := top (C ∪ D) (mem_filter.mpr ⟨mem_univ _,j,mem_union_left D hx⟩)
  have eq := eq_of_subset_of_card_le (subset_union_left (s₁ := C) (s₂ := D)) lim
  rw [eq]
  exact mem_union_right _ hyd

theorem box_eq (p : Piece S E) (hx : x ∈ E) (hy : y ∈ E) :
    box S x = box S y := by
  ext z
  constructor
  · intro hz
    exact mem_box.mpr ⟨E ∪ box S x,
      p.glue (box_piece _ _) ⟨x,mem_inter.mpr ⟨hx,mem_own_box _ _⟩⟩,
      mem_union_left _ hy,mem_union_right _ hz⟩
  intro hz
  exact mem_box.mpr ⟨E ∪ box S y,
    p.glue (box_piece _ _) ⟨y,mem_inter.mpr ⟨hy,mem_own_box _ _⟩⟩,
    mem_union_left _ hx,mem_union_right _ hz⟩

theorem box_eq_iff : box S x = box S y ↔ y ∈ box S x := by
  refine ⟨fun e ↦ e.symm ▸ mem_own_box S y, fun h ↦ ?_⟩
  exact box_eq (box_piece _ _) (mem_own_box _ _) h

theorem box_mono (i : S ⊆ T) (e : box S x = box S y) : box T x = box T y :=
  box_eq ((box_piece S x).mono i) (mem_own_box S x) (box_eq_iff.mp e)

theorem box_value {X : Type*} (f : Q → X)
    (h : ∀ D ∈ S, ∀ x ∈ D, ∀ y ∈ D, f x = f y)
    (e : box S x = box S y) : f x = f y :=
  Piece.eqOn f h (box_piece S x) x (mem_own_box _ _) y (box_eq_iff.mp e)

omit [Fintype Q] [DecidableEq Q] in
theorem count_factor {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : Q → X) (g : Q → Y)
    (hf : ∀ x ∈ E, ∀ y ∈ E, g x = g y → f x = f y) :
    (E.image f).card ≤ (E.image g).card := by
  classical
  have lift : ∀ z : X, z ∈ E.image f → ∃ x ∈ E, f x = z :=
    fun _ hz ↦ mem_image.mp hz
  by_cases he : E.Nonempty
  · obtain ⟨x,hx⟩ := he
    have choose : ∀ z : X, ∃ x : Q, z ∈ E.image f → x ∈ E ∧ f x = z := by
      intro z
      by_cases h : z ∈ E.image f
      · obtain ⟨t,ht⟩ := lift z h
        exact ⟨t,fun _ ↦ ht⟩
      exact ⟨x,fun h' ↦ (h h').elim⟩
    choose a ha using choose
    apply card_le_card_of_injOn (g ∘ a)
    · intro z hz
      exact mem_image.mpr ⟨a z,(ha z hz).1,rfl⟩
    intro u hu v hv e
    exact (ha u hu).2.symm.trans ((hf _ (ha u hu).1 _ (ha v hv).1 e).trans (ha v hv).2)
  simp [not_nonempty_iff_eq_empty.mp he]

def width (S : Finset (Finset Q)) (E : Finset Q) := (E.image (box S)).card

def parts (S : Finset (Finset Q)) := width S univ

theorem parts_anti (i : S ⊆ T) : parts T ≤ parts S :=
  count_factor _ _ (fun _ _ _ _ e ↦ box_mono i e)

theorem width_le_card (S : Finset (Finset Q)) (E : Finset Q) :
    width S E ≤ E.card := card_image_le

theorem width_mono (S : Finset (Finset Q)) (i : E ⊆ F) :
    width S E ≤ width S F := card_le_card (image_mono _ i)

theorem width_le_one (p : Piece S E) : width S E ≤ 1 := by
  exact card_le_one.mpr fun _ hu _ hv ↦ by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact box_eq p hx hy

end Cerny104
