/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Function.Iterate

/-!
# Two deterministic actions on the same ordered observations

For each action use any labels such that a later observation of the same label can be
reached by iterating that action. Count disagreements of the two actions. No action has to
be a permutation, and the two systems of labels need not coincide.
-/

@[expose] public section

namespace Cerny202.Wide

open Finset
open scoped Classical

variable {X A B C : Type*}

/-- The elements of D with largest rank in their respective fibres. -/
noncomputable def peaks (D : Finset X) (r : X → ℕ) (a : X → A) : Finset X :=
  D.filter (fun x ↦ ∀ y ∈ D, a y = a x → r y ≤ r x)

theorem mem_peaks {D : Finset X} {r : X → ℕ} {a : X → A} {x : X} :
    x ∈ peaks D r a ↔ x ∈ D ∧ ∀ y ∈ D, a y = a x → r y ≤ r x := by
  simp only [peaks, mem_filter]

theorem image_peaks [DecidableEq A] (D : Finset X) (r : X → ℕ) (a : X → A) :
    (peaks D r a).image a = D.image a := by
  apply Subset.antisymm
  · exact image_mono a (fun _ hx ↦ (mem_peaks.mp hx).1)
  intro t ht
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
  have ne : (D.filter (fun y ↦ a y = a x)).Nonempty :=
    ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨y, hy, mx⟩ := exists_max_image _ r ne
  obtain ⟨hyD, hyx⟩ := mem_filter.mp hy
  refine mem_image.mpr ⟨y, mem_peaks.mpr ⟨hyD, ?_⟩, hyx⟩
  intro z hz hzy
  exact mx z (mem_filter.mpr ⟨hz, hzy.trans hyx⟩)

theorem card_peaks [DecidableEq A] (D : Finset X) (r : X → ℕ) (a : X → A)
    (hr : Set.InjOn r D) : (peaks D r a).card = (D.image a).card := by
  have h : Set.InjOn a (peaks D r a) := by
    intro x hx y hy hxy
    obtain ⟨hxD, mx⟩ := mem_peaks.mp hx
    obtain ⟨hyD, my⟩ := mem_peaks.mp hy
    exact hr hxD hyD (le_antisymm (my x hxD hxy) (mx y hyD hxy.symm))
  rw [← image_peaks D r a, card_image_of_injOn h]

/-- A non-advancing first step traps all future iterates below the current rank
whenever this rank singles out the current point. -/
theorem blocked (f : X → X) (r : X → ℕ) (step : ∀ x, r (f x) ≤ r x + 1) (x : X)
    (unique : ∀ y, r y = r x → y = x) (hold : r (f x) ≤ r x) (k : ℕ) :
    r (f^[k] x) ≤ r x := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih.eq_or_lt with he | hl
    · rw [unique _ he]
      exact hold
    · exact (step _).trans (Nat.succ_le_of_lt hl)

/-- The order requirement on a class is directed, without any return hypothesis. -/
def Chains (D : Finset X) (r : X → ℕ) (f : X → X) (a : X → A) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, a y = a x → r x < r y → ∃ k : ℕ, f^[k] x = y

theorem Chains.step_of_not_peak {D : Finset X} {r : X → ℕ} {f : X → X} {a : X → A}
    (chain : Chains D r f a) (step : ∀ x, r (f x) ≤ r x + 1) {x : X} (hx : x ∈ D)
    (unique : ∀ y, r y = r x → y = x) (skip : x ∉ peaks D r a) :
    r (f x) = r x + 1 := by
  apply le_antisymm (step _)
  by_contra! h
  apply skip
  refine mem_peaks.mpr ⟨hx, ?_⟩
  intro y hy hyx
  by_contra! lt
  obtain ⟨k, rfl⟩ := chain x hx y hy hyx lt
  exact (blocked f r step x unique (Nat.le_of_lt_succ h) k).not_gt lt

/-- Count disagreements, with a saving of one for every component named by c.
The conditions on c only ask that equal a- or b-labels imply equal c-labels on D. -/
theorem disagreement [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (D : Finset X) (r : X → ℕ) (f g : X → X) (a : X → A) (b : X → B) (c : X → C)
    (sf : ∀ x, r (f x) ≤ r x + 1) (sg : ∀ x, r (g x) ≤ r x + 1)
    (ca : Chains D r f a) (cb : Chains D r g b)
    (ac : ∀ x ∈ D, ∀ y ∈ D, a x = a y → c x = c y)
    (bc : ∀ x ∈ D, ∀ y ∈ D, b x = b y → c x = c y)
    (distinct : ∀ x ∈ D, f x ≠ g x)
    (unique : ∀ x ∈ D, ∀ y, r y = r x → y = x)
    (next : ∀ x ∈ D, r (f x) = r x + 1 → r (g x) = r x + 1 → f x = g x) :
    D.card + (D.image c).card ≤ (D.image a).card + (D.image b).card := by
  classical
  have inj : Set.InjOn r D := fun x hx y hy h ↦ unique y hy x h
  have cover : D ⊆ peaks D r a ∪ peaks D r b := by
    intro x hx
    by_contra h
    have bad := mt mem_union.mpr h
    exact distinct x hx (next x hx
      (ca.step_of_not_peak sf hx (unique x hx) (fun h ↦ bad (.inl h)))
      (cb.step_of_not_peak sg hx (unique x hx) (fun h ↦ bad (.inr h))))
  have common : peaks D r c ⊆ peaks D r a ∩ peaks D r b := by
    intro x hx
    obtain ⟨hxD, mx⟩ := mem_peaks.mp hx
    exact mem_inter.mpr
      ⟨mem_peaks.mpr ⟨hxD, fun y hy h ↦ mx y hy (ac y hy x hxD h)⟩,
       mem_peaks.mpr ⟨hxD, fun y hy h ↦ mx y hy (bc y hy x hxD h)⟩⟩
  rw [← card_peaks D r c inj, ← card_peaks D r a inj, ← card_peaks D r b inj,
    ← card_union_add_card_inter (peaks D r a) (peaks D r b)]
  exact Nat.add_le_add (card_le_card cover) (card_le_card common)

#print axioms disagreement

end Cerny202.Wide
