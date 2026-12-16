/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Partners132

/-!
# The unused part of a word with only singletons left is a union of whole fibres
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

def Filled (δ : A → Q → Q) (C : Finset Q) (K : ℕ) (w : List A) (Y : Finset Q) :=
  ∀ y ∈ Y, mass δ C w y = K

theorem Filled.count (h : Filled δ C K w Y) :
    Y.card * K + (rest δ C w Y).card = C.card := rest_count h

theorem small_tail (h : ∀ y ∉ Y, mass δ C w y ≤ 1) :
    (go δ (rest δ C w Y) w).card = (rest δ C w Y).card := by
  apply card_image_iff.mpr
  intro a ha b hb eq
  have e := in_rest.mp ha
  exact card_le_one.mp (h _ e.2) a (in_cell.mpr ⟨e.1,rfl⟩) b
    (in_cell.mpr ⟨rest_sub hb,eq.symm⟩)

variable [Fintype Q]

namespace Capacity

variable (P : Capacity δ C r K)
include P

theorem more (h : Filled δ C K w Y) (a : Fits δ C u) :
    Filled δ C K (u++w) Y := fun _ hy ↦ P.preserve a (h _ hy)

theorem visited (h : Filled δ C K w Y) (hI : I ∈ fleet δ C r) :
    Y ⊆ go δ I w := fun _ hy ↦ P.full.mp (h _ hy) I hI

theorem total_inj (h : Filled δ C K w Y) (f : List A) :
    (go δ Y f).card = Y.card := by
  obtain ⟨I,hI⟩ := P.hub.available
  exact card_image_iff.mpr
    ((P.hub.mn.inj (P.hub.mn.steps (in_fleet.mp hI).2 w) f).mono (P.visited h hI))

theorem avoid (h : Filled δ C K w Y) (f : List A) (hx : x ∈ rest δ C w Y) :
    run δ f (run δ w x) ∉ go δ Y f := by
  obtain ⟨I,hI⟩ := P.hub.visit (rest_sub hx)
  obtain ⟨hi,hxI⟩ := in_guests.mp hI
  intro hv
  obtain ⟨y,hy,e⟩ := mem_go.mp hv
  have eq := P.hub.mn.inj (P.hub.mn.steps (in_fleet.mp hi).2 w) f
    (P.visited h hi hy) (run_mem hxI δ w) e
  exact (in_rest.mp hx).2 (eq ▸ hy)

theorem remainder (h : Filled δ C K w Y) (a : Fits δ C w)
    (s : ∀ y ∉ Y, mass δ C w y ≤ 1) (hf : (out δ f).card = r) :
    go δ (rest δ C w Y) w = rest δ C f (go δ Y f) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hz
    exact in_rest.mpr ⟨a.run (rest_sub hx),P.avoid h f hx⟩
  have fresh : Filled δ C K f (go δ Y f) :=
    fun _ hz ↦ P.minimum hf (go_sub δ Y f hz)
  have k := fresh.count
  rw [P.total_inj h] at k
  rw [small_tail s]
  exact le_of_eq (Nat.add_left_cancel (k.trans h.count.symm))

theorem solid_image (h : Filled δ C K w Y) (a : Fits δ C w)
    (s : ∀ y ∉ Y, mass δ C w y ≤ 1) :
    Solid δ C (go δ (rest δ C w Y) w) := by
  intro z hz x hx
  obtain ⟨b,p⟩ := in_partners.mp hx
  obtain ⟨f,hf,e⟩ := p.least P.hub.mn
  rw [P.remainder h a s hf] at hz ⊢
  exact in_rest.mpr ⟨b,e ▸ (in_rest.mp hz).2⟩

/-- Only the inverse implication for partners is used for the arbitrary word w. -/
theorem solid_origins (h : Filled δ C K w Y) (a : Fits δ C w)
    (s : ∀ y ∉ Y, mass δ C w y ≤ 1) :
    Solid δ C (rest δ C w Y) := by
  intro x hx
  exact P.hub.partners_in (rest_sub hx) a rest_sub
    (P.solid_image h a s _ (run_mem hx δ w))

end Capacity

end Cerny132
