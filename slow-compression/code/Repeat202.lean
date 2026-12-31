/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Chains202
public import Mathlib.Data.Fintype.EquivFin

/-!
# Paying for repeated integer levels

Each excess point beyond a single representative per level can cost at most three
disagreement positions, including the possible branching from the preceding level.
-/

@[expose] public section

namespace Cerny202.Wide

open Finset
open scoped Classical

variable {X A B C : Type*}

theorem Chains.restrict {D S : Finset X} {r : X → ℕ} {f : X → X} {a : X → A}
    (h : Chains D r f a) (sub : S ⊆ D) : Chains S r f a :=
  fun x hx y hy ↦ h x (sub hx) y (sub hy)

/-- Passing to a subset can lose at most as many coarse labels as fine ones. -/
theorem lost_classes [DecidableEq A] [DecidableEq C] (D S : Finset X)
    (a : X → A) (c : X → C) (sub : S ⊆ D)
    (ac : ∀ x ∈ D, ∀ y ∈ D, a x = a y → c x = c y) :
    (D.image c).card + (S.image a).card ≤ (S.image c).card + (D.image a).card := by
  classical
  let T := D.filter (fun x ↦ c x ∉ S.image c)
  have hA : T.image a ⊆ D.image a \ S.image a := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    obtain ⟨hxD, hm⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hxD, ?_⟩
    intro hi
    obtain ⟨y, hy, he⟩ := mem_image.mp hi
    exact hm (mem_image.mpr ⟨y, hy, ac y (sub hy) x hxD he⟩)
  have hC : D.image c \ S.image c ⊆ T.image c := by
    intro v hv
    obtain ⟨h, h'⟩ := mem_sdiff.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, h'⟩, rfl⟩
  have h : (T.image c).card ≤ (T.image a).card := by
    let lift (t : T.image c) := (mem_image.mp t.property).choose
    have spec (t : T.image c) :
        lift t ∈ T ∧ c (lift t) = t.val := (mem_image.mp t.property).choose_spec
    apply card_le_card_of_injective
      (f := fun t ↦ ⟨a (lift t), mem_image_of_mem _ (spec t).1⟩)
    intro s t eq
    have hst : a (lift s) = a (lift t) := congrArg Subtype.val eq
    have ht (q : T.image c) : lift q ∈ D := (mem_filter.mp (spec q).1).1
    exact Subtype.ext ((spec s).2.symm.trans
      ((ac _ (ht s) _ (ht t) hst).trans (spec t).2))
  have hle := (card_le_card hC).trans (h.trans (card_le_card hA))
  have hc := card_sdiff_add_card_eq_card (image_mono c sub)
  have ha := card_sdiff_add_card_eq_card (image_mono a sub)
  omega

/-- Discard at most three points per extra occurrence of an integer level.
On the remaining set both the current level and the following level are unambiguous. -/
theorem clean_levels [Fintype X] (r : X → ℕ) :
    ∃ G : Finset X,
      G.card + 3 * (Fintype.card X - (univ.image r).card) ≥ Fintype.card X ∧
      (∀ x ∈ G, ∀ y, r y = r x → y = x) ∧
      ∀ x ∈ G, ∀ y z, r y = r x + 1 → r z = r x + 1 → y = z := by
  classical
  let number : X → ℕ := fun x ↦ (Fintype.equivFin X x).val
  have hi : Set.InjOn number (univ : Finset X) :=
    fun _ _ _ _ h ↦ (Fintype.equivFin X).injective (Fin.ext h)
  let R := peaks univ number r
  have hR : R.card = (univ.image r).card := card_peaks _ _ _ hi
  have hr : Set.InjOn r R := card_image_iff.mp
    ((congrArg Finset.card (image_peaks univ number r)).trans hR.symm)
  let T := (univ : Finset X) \ R
  have ht : T.card = Fintype.card X - (univ.image r).card := by
    rw [← hR]
    exact card_sdiff_of_subset (subset_univ _)
  let L := T.image r
  let bad := L ∪ L.image Nat.pred
  let G := R.filter (fun x ↦ r x ∉ bad)
  have small : (R \ G).card ≤ 2 * T.card := by
    have hb : (R \ G).image r ⊆ bad := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      obtain ⟨h, h'⟩ := mem_sdiff.mp hx
      by_contra hh
      exact h' (mem_filter.mpr ⟨h, hh⟩)
    have hj : Set.InjOn r (R \ G : Finset X) :=
      hr.mono (show ((R \ G : Finset X) : Set X) ⊆ R from
        fun _ h ↦ (mem_sdiff.mp h).1)
    rw [← card_image_of_injOn hj]
    have hg : L.card ≤ T.card := card_image_le
    have hl : (L.image Nat.pred).card ≤ L.card := card_image_le
    have hu := card_union_le L (L.image Nat.pred)
    exact (card_le_card hb).trans (by unfold bad; omega)
  refine ⟨G, ?_, ?_, ?_⟩
  · have hs := card_sdiff_add_card_eq_card (show G ⊆ R from filter_subset _ _)
    have hu : T.card + R.card = Fintype.card X := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    omega
  · intro x hx y hy
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    apply hr _ h hy
    by_contra hn
    exact h' (mem_union.mpr (.inl
      (mem_image.mpr ⟨y, mem_sdiff.mpr ⟨mem_univ _, hn⟩, hy⟩)))
  · intro x hx y z hy hz
    have inside (t : X) (h : r t = r x + 1) : t ∈ R := by
      by_contra hn
      have htL : r t ∈ L := mem_image_of_mem r
        (show t ∈ T from mem_sdiff.mpr ⟨mem_univ _, hn⟩)
      exact (mem_filter.mp hx).2
        (mem_union.mpr (.inr (mem_image.mpr ⟨r t, htL, by rw [h]; rfl⟩)))
    exact hr (inside y hy) (inside z hz) (hy.trans hz.symm)

theorem repeated_disagreement [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : Finset X) (r : X → ℕ) (f g : X → X) (a : X → A) (b : X → B) (c : X → C)
    (sf : ∀ x, r (f x) ≤ r x + 1) (sg : ∀ x, r (g x) ≤ r x + 1)
    (ca : Chains D r f a) (cb : Chains D r g b)
    (ac : ∀ x ∈ D, ∀ y ∈ D, a x = a y → c x = c y)
    (bc : ∀ x ∈ D, ∀ y ∈ D, b x = b y → c x = c y)
    (distinct : ∀ x ∈ D, f x ≠ g x) :
    D.card + (D.image c).card ≤ (D.image a).card + (D.image b).card +
      3 * (Fintype.card X - (univ.image r).card) := by
  classical
  obtain ⟨G, sz, uniq, nxt⟩ := clean_levels r
  let S := D ∩ G
  have sub : S ⊆ D := inter_subset_left
  have good : S ⊆ G := inter_subset_right
  have main := disagreement S r f g a b c sf sg (ca.restrict sub) (cb.restrict sub)
    (fun x hx y hy ↦ ac x (sub hx) y (sub hy))
    (fun x hx y hy ↦ bc x (sub hx) y (sub hy))
    (fun x hx ↦ distinct x (sub hx))
    (fun x hx ↦ uniq x (good hx))
    (fun x hx ↦ nxt x (good hx) (f x) (g x))
  have hc := lost_classes D S a c sub ac
  have hb := card_le_card (image_mono b sub)
  have hu : (D ∪ G).card ≤ Fintype.card X := card_le_univ _
  have hs : (D ∪ G).card + S.card = D.card + G.card := card_union_add_card_inter _ _
  omega

#print axioms repeated_disagreement

end Cerny202.Wide
