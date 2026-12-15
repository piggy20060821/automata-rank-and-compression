/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Separation104

/-!
# Regularity and transitive permutation words
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Augmentation

namespace Design

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {r k : ℕ} {E : Finset Q} {w : List A}

def TransitiveUnits (δ : A → Q → Q) : Prop :=
  ∀ x y, ∃ v : List A, Function.Injective (run δ v) ∧ run δ v x = y

theorem Former.permute (m : Former δ r) (he : E ∈ images δ r)
    (i : Function.Injective (run δ w)) : E.image (run δ w) ∈ images δ r := by
  apply m.follow he
  rw [card_image_of_injective _ i,uniform he]
  have p := m.large
  omega

theorem Former.regular (m : Former δ r) (tr : TransitiveUnits δ) :
    ∃ d, Regular (images δ r) d := by
  have inc (x y : Q) : (star (images δ r) x).card ≤ (star (images δ r) y).card := by
    obtain ⟨w,i,eq⟩ := tr x y
    apply card_le_card_of_injOn (image (run δ w)) _ (image_injective i).injOn
    intro E he
    obtain ⟨a,b⟩ := mem_star.mp he
    exact mem_star.mpr ⟨m.permute a i,mem_image.mpr ⟨x,b,eq⟩⟩
  have p : 0 < Fintype.card Q := Nat.zero_lt_of_lt m.singular
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp p
  exact ⟨_,fun y ↦ le_antisymm (inc y x) (inc x y)⟩

theorem Former.regularBounds (m : Former δ r) (irr : Irred K δ)
    (g : Regular (images δ r) k) :
    2 ≤ k ∧ r*(r+1) ≤ 2*Fintype.card Q ∧ k*(r*r)+r ≤ Fintype.card Q*k+r*r ∧
    (Fintype.card Q < r*r → k ∣ r ∧ (k = r → r*r = Fintype.card Q + 1)) := by
  have l := m.linear irr
  have a := m.two irr.simple g
  obtain ⟨u,v⟩ := l.scale g m.large a m.nonempty
  refine ⟨a,v,u,?_⟩
  intro s
  obtain ⟨w,h,p⟩ := m.hasMono irr
  exact (m.test h).divisibility l g a s (m.hasLive irr h) p

theorem Former.transitiveBound (m : Former δ r) (irr : Irred K δ) (tr : TransitiveUnits δ) :
    r*(r+1) ≤ 2*Fintype.card Q ∧ (Nat.Prime r → r*r ≤ Fintype.card Q + 1) := by
  obtain ⟨k,g⟩ := m.regular tr
  obtain ⟨a,b,_,c⟩ := m.regularBounds irr g
  refine ⟨b,?_⟩
  intro hp
  by_cases s : Fintype.card Q < r*r
  · obtain ⟨h,u⟩ := c s
    rcases hp.eq_one_or_self_of_dvd _ h with one|e
    · omega
    exact (u e).le
  omega

theorem Former.thickOrbit (m : Former δ r) (irr : Irred K δ) (tr : TransitiveUnits δ)
    (d : Fintype.card Q ≤ (images δ r).card) :
    r*r ≤ Fintype.card Q + 1 := by
  obtain ⟨k,g⟩ := m.regular tr
  obtain ⟨_,_,_,rule⟩ := m.regularBounds irr g
  by_cases s : Fintype.card Q < r*r
  · obtain ⟨divs,h⟩ := rule s
    have a := (m.linear irr).balance g
    have p : r ≤ k := by
      apply Nat.le_of_mul_le_mul_left (c := Fintype.card Q) _ (Nat.zero_lt_of_lt m.singular)
      rw [← a]
      exact Nat.mul_le_mul_right _ d
    have e := le_antisymm (Nat.le_of_dvd (by have i := m.large; omega) divs) p
    exact (h e).le
  omega

end Design
#print axioms Design.Former.generalBound
#print axioms Design.Former.regularBounds
#print axioms Design.Former.transitiveBound

end Cerny104

