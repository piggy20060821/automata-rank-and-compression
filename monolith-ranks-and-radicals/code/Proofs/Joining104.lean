/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ComponentCount104

/-!
# Active sets of each cardinality consume disjoint component counts
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q : Type*} [DecidableEq Q] [Fintype Q]

/-- A family of subsets with the two closure properties used in the counting argument. -/
structure Family (Q : Type*) [DecidableEq Q] [Fintype Q] where
  sets : Finset (Finset Q)
  full : univ ∈ sets
  one : ∀ x, {x} ∈ sets
  meet : ∀ ⦃X Y⦄, X ∈ sets → Y ∈ sets → X ∩ Y ∈ sets
  join : ∀ ⦃X Y⦄, X ∈ sets → Y ∈ sets → (X ∩ Y).Nonempty → X ∪ Y ∈ sets

namespace Family

variable (F : Family Q)

/-- All sets of size strictly less than s. -/
def below (s : ℕ) := F.sets.filter fun E ↦ E.card < s

/-- Number of old components needed to cover a given set. -/
def charge (s : ℕ) (E : Finset Q) := width (F.below s) E

/-- Number of old components of the full state set. -/
def level (s : ℕ) := parts (F.below s)

/-- Same-size sets meeting at least h old components. -/
def sites (h s : ℕ) : Finset (Finset Q) :=
  F.sets.filter fun E ↦ E.card = s ∧ h ≤ F.charge s E

/-- The gap concerns the original physical states. -/
def Gap (h : ℕ) : Prop := ∀ E ∈ F.sets, E.card ≤ 1 ∨ h ≤ E.card

variable {F} {s h : ℕ} {E D C : Finset Q} {B : Finset (Finset Q)}

@[simp] theorem mem_below : E ∈ F.below s ↔ E ∈ F.sets ∧ E.card < s := mem_filter

@[simp] theorem mem_sites : E ∈ F.sites h s ↔
    E ∈ F.sets ∧ E.card = s ∧ h ≤ F.charge s E := mem_filter

@[simp] theorem level_zero (F : Family Q) : F.level 0 = Fintype.card Q := by
  simp [level,below]

theorem level_one (F : Family Q) : F.level (Fintype.card Q + 1) ≤ 1 := by
  apply full_parts
  exact mem_below.mpr ⟨F.full, by simp⟩

theorem under (hh : E ∈ F.below s) : F.charge s E ≤ 1 :=
  width_le_one (.part hh)

theorem of_piece (incl : B ⊆ F.sets) (H : Piece B C) : C ∈ F.sets := by
  induction H with
  | point x => exact F.one x
  | part e => exact incl e
  | glue _ _ t p q => exact F.join p q t

theorem small_inter (he : E ∈ F.sites h s) (hc : C ∈ F.sets) (avoid : ¬ E ⊆ C) :
    F.charge s (E ∩ C) ≤ 1 := by
  have hE := mem_sites.mp he
  apply under
  refine mem_below.mpr ⟨F.meet hE.1 hc,?_⟩
  rw [← hE.2.1]
  exact card_lt_card ⟨inter_subset_left,fun inc ↦ avoid (inc.trans inter_subset_right)⟩

private theorem uncover (hh : 3 ≤ h) (he : E ∈ F.sites h s)
    (incl : B ⊆ F.sites h s) (skip : E ∉ B) (p : Piece (F.below s ∪ B) C) :
    ¬ E ⊆ C := by
  obtain ⟨_,sz,big⟩ := mem_sites.mp he
  have upper := width_le_card (F.below s) E
  change F.charge s E ≤ E.card at upper
  have incl' : F.below s ∪ B ⊆ F.sets := by
    intro X hX
    rcases mem_union.mp hX with a|b
    · exact (mem_below.mp a).1
    exact (mem_sites.mp (incl b)).1
  induction p with
  | point x =>
    intro inc
    have t := card_le_card inc
    rw [card_singleton] at t
    omega
  | @part X x =>
    intro inc
    rcases mem_union.mp x with a|b
    · have t := (mem_below.mp a).2
      have v := card_le_card inc
      omega
    have z := (mem_sites.mp (incl b)).2.1
    exact skip ((eq_of_subset_of_card_le inc (by omega)).symm ▸ b)
  | @glue X Y hx hy _ ix iy =>
    intro inc
    have t := small_inter he (of_piece incl' hx) ix
    have v := small_inter he (of_piece incl' hy) iy
    have q : E ⊆ (E ∩ X) ∪ (E ∩ Y) := by
      intro x hxe
      rcases mem_union.mp (inc hxe) with u|w
      · exact mem_union_left _ (mem_inter.mpr ⟨hxe,u⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨hxe,w⟩)
    have k := width_mono (F.below s) q
    unfold charge at t v big
    unfold width at t v k big
    rw [image_union] at k
    have z := k.trans (card_union_le _ _)
    omega

/-- Other sites of the same level cannot put two old components of E together. -/
theorem charge_unchanged (hh : 3 ≤ h) (he : E ∈ F.sites h s)
    (incl : B ⊆ F.sites h s) (skip : E ∉ B) :
    width (F.below s ∪ B) E = F.charge s E := by
  apply Nat.le_antisymm
  · exact count_factor _ _ fun _ _ _ _ e ↦ box_mono subset_union_left e
  apply count_factor
  intro x hx y hy xy
  let C := box (F.below s ∪ B) x
  have p := box_piece (F.below s ∪ B) x
  have incl' : F.below s ∪ B ⊆ F.sets := by
    intro X hX
    rcases mem_union.mp hX with a|b
    · exact (mem_below.mp a).1
    exact (mem_sites.mp (incl b)).1
  have avoid := uncover hh he incl skip p
  have short := small_inter he (of_piece incl' p) avoid
  have xC : x ∈ E ∩ C := mem_inter.mpr ⟨hx,mem_own_box _ _⟩
  have yC : y ∈ E ∩ C := mem_inter.mpr ⟨hy,box_eq_iff.mp xy⟩
  exact card_le_one.mp short _ (mem_image_of_mem _ xC) _ (mem_image_of_mem _ yC)

theorem joins_exact (hh : 3 ≤ h) (incl : B ⊆ F.sites h s) :
    parts (F.below s ∪ B) + ∑ E ∈ B, (F.charge s E - 1) = F.level s := by
  induction B using Finset.induction_on with
  | empty => simp [level]
  | @insert E B skip ih =>
    have he := incl (mem_insert_self E B)
    have i : B ⊆ F.sites h s := (subset_insert E B).trans incl
    have hE := (mem_sites.mp he).2.2
    have p := width_le_card (F.below s) E
    change F.charge s E ≤ E.card at p
    have ne : E.Nonempty := card_pos.mp (by omega)
    have j := add_piece (F.below s ∪ B) ne
    rw [charge_unchanged hh he i skip] at j
    rw [union_insert,sum_insert skip]
    have prev := ih i
    omega

theorem joins (F : Family Q) (s : ℕ) (hh : 3 ≤ h) :
    F.level (s + 1) + ∑ E ∈ F.sites h s, (F.charge s E - 1) ≤ F.level s := by
  have p : F.below s ∪ F.sites h s ⊆ F.below (s+1) := by
    intro E he
    rcases mem_union.mp he with u|v
    · obtain ⟨hx,ht⟩ := mem_below.mp u
      exact mem_below.mpr ⟨hx,by omega⟩
    obtain ⟨hx,ht,_⟩ := mem_sites.mp v
    exact mem_below.mpr ⟨hx,by omega⟩
  exact le_trans (Nat.add_le_add_right (parts_anti p) _)
    (le_of_eq (joins_exact hh (Subset.refl (F.sites h s))))
    
theorem site_sum (incl : B ⊆ F.sites h s) :
    B.card * (h-1) ≤ ∑ E ∈ B, (F.charge s E - 1) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert E B he ih =>
    rw [sum_insert he,card_insert_of_notMem he,Nat.succ_mul]
    have a := (mem_sites.mp (incl (mem_insert_self E B))).2.2
    have b := ih ((subset_insert E B).trans incl)
    omega

theorem level_cost (F : Family Q) (s : ℕ) (hh : 3 ≤ h) :
    F.level (s+1) + (F.sites h s).card * (h-1) ≤ F.level s :=
  (Nat.add_le_add_left (site_sum (Subset.refl (F.sites h s))) _).trans (F.joins s hh)

end Family

end Cerny104
