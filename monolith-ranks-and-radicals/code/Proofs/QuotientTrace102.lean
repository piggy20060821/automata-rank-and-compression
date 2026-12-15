/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WordTests102

/-!
# A proper quotient forces a fixed point for every word if the algebra is simple
-/

@[expose] public section

noncomputable section

namespace Cerny102

namespace Action

open Finset Function

variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- Number of fixed states, with multiplicity one per state. -/
def fixedCount (f : B → B) : ℕ := ∑ x : B, if f x = x then 1 else 0

@[simp]
theorem fixedCount_id : fixedCount (id : B → B) = Fintype.card B := by
  simp [fixedCount]

theorem fixed_comp (f g : B → B) : fixedCount (g ∘ f) = fixedCount (f ∘ g) := by
  calc
    fixedCount (g ∘ f) = ∑ x : B, ∑ y : B,
        if f x = y then (if g y = x then 1 else 0 : ℕ) else 0 := by
      simp [fixedCount]
    _ = ∑ y : B, ∑ x : B, if g y = x then (if f x = y then 1 else 0 : ℕ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
      by_cases a : f x = y <;> by_cases b : g y = x <;> simp [a, b]
    _ = fixedCount (f ∘ g) := by simp [fixedCount]

variable (M : Action Q) (o : Q)

/-- Trace on the quotient, written as a linear combination of physical tests. -/
def quotientTrace (p : Q → B) (s : B → Q) : Mat o →ₗ[ℂ] ℂ :=
  ∑ c : B, observe o (fun z ↦ if p z = c then 1 else 0) (s c)

theorem quotientTrace_aug (p : Q → B) (s : B → Q) (f : Q → Q) :
    quotientTrace o p s (aug o f) = (fixedCount (p ∘ f ∘ s) : ℂ) - 1 := by
  simp [quotientTrace, LinearMap.sum_apply, sum_sub_distrib, fixedCount]

theorem quotientTrace_one {p : Q → B} {s : B → Q} (h : RightInverse s p) :
    quotientTrace o p s 1 = (Fintype.card B : ℂ) - 1 := by
  simpa [show p ∘ s = id from funext h] using quotientTrace_aug o p s id

theorem quotientTrace_cyclic {p : Q → B} {s : B → Q} (h : RightInverse s p)
    (hp : M.Stable (fun x y ↦ p x = p y)) (x y : M.algebra o) :
    quotientTrace o p s (↑(x * y)) = quotientTrace o p s (↑(y * x)) := by
  apply M.cyclic_span
  intro f g hf hg
  have comp (a b : Q → Q) (hb : M.mem b) :
      p ∘ (b ∘ a) ∘ s = (p ∘ b ∘ s) ∘ (p ∘ a ∘ s) := by
    funext i
    exact hp b hb (a (s i)) (s (p (a (s i)))) (h (p (a (s i)))).symm
  rw [quotientTrace_aug, quotientTrace_aug, comp f g hg, comp g f hf, fixed_comp]

/-- No fixed-point-free transformation is compatible with a proper quotient in the
simple-algebra case. Neither transitivity nor the existence of a reset is needed. -/
theorem fixed_of_quotient [IsSimpleRing (M.algebra o)] {p : Q → B} {s : B → Q}
    (h : RightInverse s p) (hp : M.Stable (fun x y ↦ p x = p y))
    (hlo : 1 < Fintype.card B) (hhi : Fintype.card B < Fintype.card Q)
    {f : Q → Q} (hf : M.mem f) : ∃ x, f x = x := by
  by_contra! der
  have z : fixedCount f = 0 := sum_eq_zero fun i _ ↦ by simp [der i]
  let a : M.algebra o := ⟨aug o f, M.aug_mem o hf⟩
  let i := (M.algebra o).val.toLinearMap
  have he := trace_proportional ((quotientTrace o (id : Q → Q) id).comp i)
    ((quotientTrace o p s).comp i)
    (M.quotientTrace_cyclic o (show RightInverse (id : Q → Q) id from fun _ ↦ rfl)
      (fun g _ _ _ e ↦ congrArg g e)) (M.quotientTrace_cyclic o h hp) a
  change quotientTrace o id id (aug o f) * quotientTrace o p s 1 =
    quotientTrace o (id : Q → Q) id 1 * quotientTrace o p s (aug o f) at he
  rw [quotientTrace_aug, quotientTrace_one o h,
    quotientTrace_one o (show RightInverse (id : Q → Q) id from fun _ ↦ rfl),
    quotientTrace_aug, show id ∘ f ∘ id = f from rfl, z, Nat.cast_zero] at he
  let k := fixedCount (p ∘ f ∘ s)
  have hn : Fintype.card B + Fintype.card Q * k = Fintype.card Q + k := by
    have hc : (Fintype.card B : ℂ) + Fintype.card Q * (k : ℂ) = Fintype.card Q + (k : ℂ) := by
      unfold k
      linear_combination -he
    exact_mod_cast hc
  by_cases hk : k = 0
  · simp [hk] at hn
    omega
  · have ha : Fintype.card Q - 1 ≤ (Fintype.card Q - 1) * k :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)
    rw [Nat.sub_mul, one_mul] at ha
    omega

theorem fixed_of_monolith [IsSimpleRing (M.algebra o)] {r : Q → Q → Prop}
    (hr : M.Monolith r) {f : Q → Q} (hf : M.mem f) : ∃ x, f x = x := by
  classical
  let S : Setoid Q := ⟨r, hr.eqv⟩
  let p := Quotient.mk S
  let _ : Fintype (Quotient S) := Fintype.ofFinite _
  have eq (x y : Q) : p x = p y ↔ r x y := Quotient.eq
  obtain ⟨x, y, h⟩ := hr.apart
  obtain ⟨a, b, hne, hab⟩ := hr.pair
  have ps : Surjective p := Quotient.mk_surjective
  have low : 1 < Fintype.card (Quotient S) :=
    Fintype.one_lt_card_iff.mpr ⟨p x, p y, fun e ↦ h ((eq _ _).mp e)⟩
  have high := Fintype.card_lt_of_surjective_not_injective p ps
    (fun j ↦ hne (j ((eq _ _).mpr hab)))
  exact M.fixed_of_quotient o (rightInverse_surjInv ps)
    (fun g hg x y e ↦ (eq _ _).mpr (hr.stable g hg x y ((eq _ _).mp e))) low high hf

end Action

#print axioms Action.fixed_of_quotient
#print axioms Action.fixed_of_monolith

end Cerny102
