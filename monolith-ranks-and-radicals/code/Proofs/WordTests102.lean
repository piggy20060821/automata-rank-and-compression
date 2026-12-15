/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import NaturalAction102

/-!
# Separating word operators by two-sided tests
-/

@[expose] public section

noncomputable section

namespace Cerny102

namespace Action

variable {Q : Type*} (M : Action Q) (o : Q)

/-- A transformation with at least two image points. -/
def Varies {α β : Type*} (f : α → β) : Prop := ∃ x y, f x ≠ f y

variable [DecidableEq Q] [Fintype Q]

def test (h : Q → ℂ) (x y : Q) : Mat o →ₗ[ℂ] ℂ := observe o h x - observe o h y

@[simp]
theorem test_aug (h : Q → ℂ) (x y : Q) (f : Q → Q) :
    test o h x y (aug o f) = h (f x) - h (f y) := by
  simp only [test, LinearMap.sub_apply, observe_aug]
  ring

@[simp]
theorem test_one (h : Q → ℂ) (x y : Q) : test o h x y 1 = h x - h y := by
  simpa using test_aug o h x y id

theorem aug_ne_zero {f : Q → Q} (hf : Varies f) : aug o f ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := hf
  intro he
  have h := test_aug o (fun z ↦ if f x = z then 1 else 0) x y f
  simp [he, hxy] at h

theorem aug_inj {f g : Q → Q} (hf : Varies f) (he : aug o f = aug o g) : f = g := by
  funext x
  obtain ⟨u, v, huv⟩ := hf
  obtain ⟨y, hy⟩ : ∃ y, f x ≠ f y := by
    by_cases h : f x = f u
    · exact ⟨v, h.symm ▸ huv⟩
    · exact ⟨u, h⟩
  by_contra h
  have ha := congrArg (test o (fun z ↦ if f x = z then 1 else 0) x y) he
  norm_num [h, hy] at ha
  split at ha <;> norm_num at ha

/-- Tests that are cyclic on word pairs are cyclic on the entire word algebra. -/
theorem cyclic_span (l : Mat o →ₗ[ℂ] ℂ)
    (h : ∀ f g, M.mem f → M.mem g → l (aug o (g ∘ f)) = l (aug o (f ∘ g)))
    (x y : M.algebra o) : l (↑(x * y)) = l (↑(y * x)) := by
  change l (x.val * y.val) = l (y.val * x.val)
  apply Submodule.span_induction₂ (p := fun u v _ _ ↦ l (u * v) = l (v * u))
    _ _ _ _ _ _ _ (M.span_words o x.property) (M.span_words o y.property)
  · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    rw [aug_mul, aug_mul, h f g hf hg]
  · intros; simp
  · intros; simp
  · intro a b c _ _ _ ha hb
    simp only [add_mul, mul_add, map_add, ha, hb]
  · intro a b c _ _ _ ha hb
    simp only [add_mul, mul_add, map_add, ha, hb]
  · intro r a b _ _ ha
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, ha]
  · intro r a b _ _ ha
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, ha]

variable [IsSimpleRing (M.algebra o)]

/-- In the simple case, if every two-sided word context makes a test vanish on the
operator d, and the test sees the identity, then d vanishes. -/
theorem detect (l : Mat o →ₗ[ℂ] ℂ) (hl : l 1 ≠ 0) {d : Mat o} (hd : d ∈ M.algebra o)
    (kill : ∀ f g, M.mem f → M.mem g → l (aug o f * d * aug o g) = 0) : d = 0 := by
  let a : M.algebra o := ⟨d, hd⟩
  have ha : a = 0 := by
    apply sandwich_eq_zero (l.comp (M.algebra o).val.toLinearMap) hl
    intro x y
    change l (x.val * d * y.val) = 0
    apply Submodule.span_induction₂ (p := fun u v _ _ ↦ l (u * d * v) = 0)
      _ _ _ _ _ _ _ (M.span_words o x.property) (M.span_words o y.property)
    · rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      exact kill f g hf hg
    · intros; simp
    · intros; simp
    · intro b c z _ _ _ hb hc
      simp only [add_mul, map_add, hb, hc, add_zero]
    · intro b c z _ _ _ hb hc
      simp only [mul_add, map_add, hb, hc, add_zero]
    · intro r b c _ _ hb
      simp only [smul_mul_assoc, map_smul, hb, smul_zero]
    · intro r b c _ _ hb
      simp only [mul_smul_comm, map_smul, hb, smul_zero]
  exact congrArg Subtype.val ha

include o

/-- Every pair can be distinguished by a prefix followed by a given nonconstant word. -/
theorem distinguishes {f : Q → Q} (mf : M.mem f) (vf : Varies f) {x y : Q} (h : x ≠ y) :
    ∃ u, M.mem u ∧ f (u x) ≠ f (u y) := by
  by_contra! he
  apply aug_ne_zero o vf
  apply M.detect o (test o (fun z ↦ if x = z then 1 else 0) x y)
    (by simp [h]) (M.aug_mem o mf)
  intro u v hu _
  simp [aug_mul, he u hu]

/-- The image of a nonconstant word cannot fit into a single proper congruence class. -/
theorem across {s : Q → Q → Prop} (hs : M.Monolith s)
    {f : Q → Q} (mf : M.mem f) (vf : Varies f) : ∃ x y, ¬s (f x) (f y) := by
  classical
  obtain ⟨x, y, h⟩ := hs.apart
  by_contra! he
  apply aug_ne_zero o vf
  apply M.detect o (test o (fun z ↦ if s x z then 1 else 0) x y)
    (by simp [h, hs.eqv.refl]) (M.aug_mem o mf)
  intro u v _ hv
  have r := hs.stable v hv _ _ (he (u x) (u y))
  have iff : s x (v (f (u x))) ↔ s x (v (f (u y))) :=
    ⟨fun h₁ ↦ hs.eqv.trans h₁ r, fun h₂ ↦ hs.eqv.trans h₂ (hs.eqv.symm r)⟩
  simp only [aug_mul, test_aug, Function.comp_apply, iff, sub_self]

/-- All right continuations observed through one nonconstant colouring separate maps. -/
theorem distinguish_maps {h : Q → ℂ} (vh : Varies h) {f g : Q → Q} (mf : M.mem f)
    (mg : M.mem g) (vf : Varies f)
    (invis : ∀ u, M.mem u → ∀ z, h (u (f z)) = h (u (g z))) : f = g := by
  obtain ⟨x, y, hxy⟩ := vh
  apply aug_inj o vf
  apply sub_eq_zero.mp
  apply M.detect o (test o h x y) (by simpa using sub_ne_zero.mpr hxy)
    ((M.algebra o).sub_mem (M.aug_mem o mf) (M.aug_mem o mg))
  intro u v _ hv
  simp only [mul_sub, sub_mul, aug_mul, map_sub, test_aug, Function.comp_apply, invis v hv,
    sub_self]

end Action

#print axioms Action.distinguishes
#print axioms Action.across
#print axioms Action.distinguish_maps

end Cerny102
