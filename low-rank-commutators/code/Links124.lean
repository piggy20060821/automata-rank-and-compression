/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cuts124
public import Augmentation104

/-!
# A short list distinguishing cuts on the orbit of one ordered pair
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

/-- No nontrivial two-colouring agrees on the whole pair orbit. -/
def Links (δ : A → Q → Q) (x y : Q) : Prop :=
  ∀ C : Q → Prop, (∃ z, C z) → (∃ z, ¬ C z) →
    ∃ w, ¬ (C (run δ w x) ↔ C (run δ w y))

omit [Fintype Q] [DecidableEq Q] in
theorem simple_links (H : Simple δ) (ne : x ≠ y) : Links δ x y := by
  rintro C ⟨p,a⟩ ⟨q,b⟩
  let r (z h : Q) := ∀ w, C (run δ w z) ↔ C (run δ w h)
  by_contra! bad
  have same : r x y := fun w ↦ bad w
  have eq : Equivalence r :=
    ⟨fun _ _ ↦ Iff.rfl,fun h w ↦ (h w).symm,fun h l w ↦ (h w).trans (l w)⟩
  have ca : ∀ d z h, r z h → r (δ d z) (δ d h) := fun d _ _ m w ↦ m (d::w)
  exact b ((H _ eq ca ⟨_,_,ne,same⟩ p q []).mp a)

def unit (x y : Q) := if y = x then (1:ℝ) else 0

theorem transport (δ : A → Q → Q) (w : List A) (x : Q) :
    act δ w (unit x) = unit (run δ w x) := by
  funext z
  rw [act_apply,sum_eq_single x]
  · simp [unit,eq_comm]
  · intro y _ n
    simp [unit,n]
  simp

open scoped Classical in
def read (C : Q → Prop) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x ∈ univ.filter C, f x
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [mul_sum]

theorem read_unit (C : Q → Prop) (x : Q) [Decidable (C x)] :
    read C (unit x) = if C x then 1 else 0 := by
  classical
  change (∑ y ∈ univ.filter C, unit x y) = _
  by_cases b : C x
  · rw [sum_eq_single x]
    · simp [unit,b]
    · intro y _ n
      simp [unit,n]
    simp [b]
  rw [ite_eq_right b]
  apply sum_eq_zero
  intro y l
  have ne : y ≠ x := by rintro rfl; exact b (mem_filter.mp l).2
  simp [unit,ne]

theorem read_pair (C : Q → Prop) (p q : Q) :
    read C (unit p - unit q) = 0 ↔ (C p ↔ C q) := by
  classical
  rw [map_sub,read_unit,read_unit,sub_eq_zero]
  by_cases a : C p <;> by_cases b : C q <;> simp [a,b]

theorem Links.short (H : Links δ x y) :
    ∃ S : Finset (List A), S.card ≤ Fintype.card Q ∧
      (∑ w ∈ S, w.length) ≤ (Fintype.card Q).choose 2 ∧
      ∀ C : Q → Prop, (∃ z, C z) → (∃ z, ¬ C z) →
        ∃ w ∈ S, ¬ (C (run δ w x) ↔ C (run δ w y)) := by
  obtain ⟨S,q⟩ := has_frame δ (unit x - unit y)
  refine ⟨S,q.size,q.total,?_⟩
  intro C a b
  by_contra! bad
  have h : rows δ (unit x - unit y) S ≤ LinearMap.ker (read C) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,m,rfl⟩
    change act δ w (unit x - unit y) ∈ LinearMap.ker (read C)
    rw [LinearMap.mem_ker,map_sub (act δ w),transport,transport,read_pair]
    exact bad _ m
  obtain ⟨v,ne⟩ := H _ a b
  have e : act δ v (unit x - unit y) ∈ LinearMap.ker (read C) := h (q.sees v)
  rw [LinearMap.mem_ker,map_sub (act δ v),transport,transport,read_pair] at e
  exact ne e

end Cerny124
