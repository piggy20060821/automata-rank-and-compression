/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Common110

/-!
# Removing states without a one-letter collision
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

/-- No state in P can be merged with another state in one letter. -/
def Clean (δ : A → Q → Q) (P : Finset Q) : Prop :=
  ∀ a, ∀ ⦃x⦄, x ∈ P → ∀ ⦃y⦄, δ a x = δ a y → x = y

def marks (δ : A → Q → Q) (P : Finset Q) (a : A) := P.image (δ a) \ P
def gaps (δ : A → Q → Q) (P : Finset Q) (a : A) := P \ P.image (δ a)

/-- Only the gaps are moved. They are put in bijection with the marks. -/
structure Wiring (δ : A → Q → Q) (P : Finset Q) where
  clean : Clean δ P
  links : ∀ a, ↥(gaps δ P a) ≃ ↥(marks δ P a)

theorem Clean.equip (ok : Clean δ P) (a : A) :
    Fintype.card ↥(gaps δ P a) = Fintype.card ↥(marks δ P a) := by
  have inj : Set.InjOn (δ a) ↑P := fun _ mx _ _ e ↦ ok a mx e
  rw [Fintype.card_coe, Fintype.card_coe, gaps, marks, card_sdiff, card_sdiff,
    card_image_of_injOn inj, inter_comm]

def Clean.wire (ok : Clean δ P) : Wiring δ P :=
  ⟨ok, fun a ↦ Fintype.equivOfCardEq (ok.equip a)⟩

namespace Wiring

variable (W : Wiring δ P)

def plug (a : A) (z : Q) : Q :=
  if h : z ∈ gaps δ P a then (W.links a ⟨z,h⟩).val else z

/-- Only its restriction to the complement of P is used. -/
def machine (a : A) (x : Q) : Q := W.plug a (δ a x)

theorem gap_mark (hz : z ∈ gaps δ P a) :
    W.plug a z ∈ marks δ P a := by
  rw [plug, dite_eq_left hz]
  exact (W.links a ⟨z,hz⟩).property

theorem on_gap (hz : z ∈ gaps δ P a) :
    W.plug a z = (W.links a ⟨z,hz⟩).val := by rw [plug, dite_eq_left hz]

theorem no_gap (hz : z ∉ gaps δ P a) : W.plug a z = z := by rw [plug, dite_eq_right hz]

theorem outside_fixed (hz : z ∉ P) : W.plug a z = z :=
  W.no_gap (fun b ↦ hz (mem_sdiff.mp b).1)

include W in
theorem clean_gap (hx : x ∉ P) (a : A) : δ a x ∉ P.image (δ a) := by
  intro b
  obtain ⟨p,mp,eq⟩ := mem_image.mp b
  exact hx (W.clean a mp eq ▸ mp)

theorem changed (hx : x ∉ P) :
    W.machine a x ∈ marks δ P a ↔ δ a x ∈ P := by
  constructor
  · intro m
    by_contra bad
    rw [machine, W.outside_fixed bad] at m
    exact W.clean_gap hx a (mem_sdiff.mp m).1
  · exact fun m ↦ W.gap_mark (mem_sdiff.mpr ⟨m,W.clean_gap hx a⟩)

theorem stays (a : A) (hx : x ∉ P) : W.machine a x ∉ P := by
  by_cases hy : δ a x ∈ P
  · exact (mem_sdiff.mp ((W.changed hx).mpr hy)).2
  · rwa [machine, W.outside_fixed hy]

theorem unchanged (h : W.machine a x ∉ marks δ P a) :
    W.machine a x = δ a x := by
  apply W.no_gap
  exact fun g ↦ h (W.gap_mark g)

theorem agree (hx : x ∉ P) (hy : y ∉ P) :
    W.machine a x = W.machine a y ↔ δ a x = δ a y := by
  refine ⟨fun h ↦ ?_,congrArg (W.plug a)⟩
  by_cases h₁ : W.machine a y ∈ marks δ P a
  · have g₁ : δ a x ∈ gaps δ P a := mem_sdiff.mpr
      ⟨(W.changed hx).mp (h.symm ▸ h₁),W.clean_gap hx a⟩
    have g₂ : δ a y ∈ gaps δ P a := mem_sdiff.mpr
      ⟨(W.changed hy).mp h₁,W.clean_gap hy a⟩
    rw [machine, machine,W.on_gap g₁,W.on_gap g₂] at h
    exact congrArg Subtype.val ((W.links a).injective (Subtype.ext h))
  · have h₂ : W.machine a x ∉ marks δ P a := h.symm ▸ h₁
    rwa [W.unchanged h₁, W.unchanged h₂] at h

end Wiring

end Cerny111
