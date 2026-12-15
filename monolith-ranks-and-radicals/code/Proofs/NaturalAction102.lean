/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SimpleTrace102

/-!
# Complex augmentation in the basis of differences from a reference state
-/

@[expose] public section

noncomputable section

namespace Cerny102

open Finset Matrix

/-- A monoid of actual transformations, composed in order of reading. -/
structure Action (Q : Type*) where
  mem : (Q → Q) → Prop
  empty : mem id
  seq {f g : Q → Q} : mem f → mem g → mem (g ∘ f)

namespace Action

variable {Q A : Type*}

/-- The transformations realized by finite words on the given complete transition table. -/
def words (δ : A → Q → Q) : Action Q where
  mem f := ∃ w : List A, f = fun x ↦ w.foldl (fun s a ↦ δ a s) x
  empty := ⟨[], rfl⟩
  seq := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u ++ v, by funext x; simp⟩

/-- Stability under all transformations. -/
def Stable (M : Action Q) (r : Q → Q → Prop) : Prop :=
  ∀ f, M.mem f → ∀ x y, r x y → r (f x) (f y)

/-- The relation is a least nonidentity congruence and is not universal. -/
structure Monolith (M : Action Q) (s : Q → Q → Prop) : Prop where
  eqv : Equivalence s
  stable : M.Stable s
  apart : ∃ x y, ¬s x y
  pair : ∃ x y, x ≠ y ∧ s x y
  least : ∀ r, Equivalence r → M.Stable r → (∃ x y, x ≠ y ∧ r x y) →
    ∀ x y, s x y → r x y

variable (M : Action Q) (o : Q)

abbrev Ix := {x : Q // x ≠ o}

abbrev Mat := Matrix (Ix o) (Ix o) ℂ

variable [DecidableEq Q]

/-- Row i represents the image of eᵢ − eₒ in this basis. -/
def aug (f : Q → Q) : Mat o := Matrix.of fun i j ↦
  (if f i = j.val then 1 else 0) - (if f o = j.val then 1 else 0)

@[simp]
theorem aug_id : aug o id = 1 := by
  ext i j
  simp [aug, Matrix.one_apply, Ne.symm j.property, Subtype.val_inj]

variable [Fintype Q]

private theorem delta_sum (x : Q) (h : Q → ℂ) :
    ∑ i : Ix o, (if x = i.val then (1 : ℂ) else 0) * (h i - h o) = h x - h o := by
  by_cases hx : x = o
  · subst x
    rw [sub_self]
    exact sum_eq_zero fun i _ ↦ by simp [Ne.symm i.property]
  · rw [sum_eq_single (⟨x, hx⟩ : Ix o)]
    · simp
    · intro i _ hi
      have hix : x ≠ i.val := fun e ↦ hi (Subtype.ext e.symm)
      simp [hix]
    · simp

theorem aug_eval (f : Q → Q) (i : Ix o) (h : Q → ℂ) :
    ∑ j : Ix o, aug o f i j * (h j - h o) = h (f i) - h (f o) := by
  simp only [aug, Matrix.of_apply, sub_mul, sum_sub_distrib]
  rw [delta_sum o _ h, delta_sum o _ h]
  ring

theorem aug_mul (f g : Q → Q) : aug o f * aug o g = aug o (g ∘ f) := by
  ext i j
  rw [Matrix.mul_apply]
  exact aug_eval o f i (fun x ↦ if g x = j.val then 1 else 0)

/-- A linear functional measuring the image of the difference eₓ − eₒ. -/
def observe (h : Q → ℂ) (x : Q) : Mat o →ₗ[ℂ] ℂ where
  toFun a := if e : x ≠ o then ∑ j : Ix o, a ⟨x, e⟩ j * (h j - h o) else 0
  map_add' := by
    intro a b
    by_cases e : x ≠ o <;> simp [e, add_mul, sum_add_distrib]
  map_smul' := by
    intro c a
    by_cases e : x ≠ o <;> simp [e, mul_assoc, Finset.mul_sum]

@[simp]
theorem observe_aug (h : Q → ℂ) (x : Q) (f : Q → Q) :
    observe o h x (aug o f) = h (f x) - h (f o) := by
  by_cases e : x ≠ o
  · simpa [observe, e] using aug_eval o f ⟨x, e⟩ h
  · simp [observe, not_not.mp e]

/-- The word algebra acting on augmentation in explicit coordinates. -/
def algebra : Subalgebra ℂ (Mat o) := Algebra.adjoin ℂ (aug o '' {f | M.mem f})

theorem aug_mem {f : Q → Q} (hf : M.mem f) : aug o f ∈ M.algebra o :=
  Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem span_words {x : Mat o} (hx : x ∈ M.algebra o) :
    x ∈ Submodule.span ℂ (aug o '' {f | M.mem f}) := by
  let D : Submonoid (Mat o) := {
    carrier := aug o '' {f | M.mem f}
    one_mem' := ⟨id, M.empty, aug_id o⟩
    mul_mem' := by
      rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact ⟨g ∘ f, M.seq hf hg, (aug_mul o f g).symm⟩ }
  change x ∈ (Algebra.adjoin ℂ (D : Set (Mat o))).toSubmodule at hx
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
  exact hx

end Action

#print axioms Action.aug_mul
#print axioms Action.span_words

end Cerny102

