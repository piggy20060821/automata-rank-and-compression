/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Library189

/-!
# Simultaneous transfer of all signed relations away from one set of physical states
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}


variable {T : Finset (List A × Q)}

theorem Delta.extend (d : Delta δ z L U e T)
    (a : (Q → ℝ) →ₗ[ℝ] ℝ) (old : ∀ v ∈ L, ∀ y, a (col δ z (v,y)) = 0)
    (fresh : ∀ j ∈ T, a (col δ z j) = 0) (hu : u ∈ U) (hv : v ∈ L) (y : Q) :
    a (col δ z (u++v,y)) = 0 := by
  have le : generated (col δ z) ((L ×ˢ univ) ∪ T) ≤ LinearMap.ker a := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨w,x⟩,hj,rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    rcases mem_union.mp hj with p|p
    · exact old w (mem_product.mp p).1 x
    exact fresh _ p
  exact LinearMap.mem_ker.mp (le (d.span u hu v hv y))

/-- Two current positions have the same answers across the whole library. -/
def same (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (x y : Q) : Prop :=
  ∀ v ∈ L, run δ (v++z) x = run δ (v++z) y

theorem Delta.follows (d : Delta δ z L U e T)
    {x y : Q} (cx : ¬hit δ z T x) (cy : ¬hit δ z T y) (old : same δ z L x y)
    (hu : u ∈ U) : same δ z L (run δ u x) (run δ u y) := by
  let a : (Q → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R:=ℝ) (φ:=fun _ : Q ↦ ℝ) x - LinearMap.proj y
  have o : ∀ v ∈ L, ∀ i, a (col δ z (v,i)) = 0 := by
    intro v hv i
    change col δ z (v,i) x - col δ z (v,i) y = 0
    simp only [col,old v hv,sub_self]
  have f : ∀ j ∈ T, a (col δ z j) = 0 := by
    intro j hj
    change col δ z j x - col δ z j y = 0
    rw [clear cx hj,clear cy hj,sub_self]
  intro v hv
  let i := run δ (v ++ z) (run δ u y)
  have eq := d.extend a o f hu hv i
  change col δ z (u++v,i) x - col δ z (u++v,i) y = 0 at eq
  rw [col_cat,col_cat,sub_eq_zero] at eq
  simpa [col,i] using eq

/-- Apply a row on the input labels to a column on the physical states at cut t. -/
def read (δ : A → Q → Q) (t : List A) (f : Q → ℝ) : (Q → ℝ) →ₗ[ℝ] ℝ :=
  ∑ x, f x • LinearMap.proj (run δ t x)

omit [DecidableEq Q] [DecidableEq A] in
theorem read_val (δ : A → Q → Q) (t : List A) (f g : Q → ℝ) :
    read δ t f g = ∑ x, f x * g (run δ t x) := by
  simp [read,LinearMap.sum_apply]

/-- Library readings all vanish after a given prefix. -/
def silent (δ : A → Q → Q) (z : List A) (L : Finset (List A))
    (t : List A) (f : Q → ℝ) : Prop :=
  ∀ v ∈ L, ∀ y, read δ t f (col δ z (v,y)) = 0

theorem Delta.transmit (d : Delta δ z L U e T)
    {f : Q → ℝ} (live : ∀ x, f x ≠ 0 → ¬hit δ z T (run δ t x))
    (old : silent δ z L t f) (hu : u ∈ U) : silent δ z L (t++u) f := by
  have f' : ∀ j ∈ T, read δ t f (col δ z j) = 0 := by
    intro j hj
    rw [read_val]
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases fx : f x = 0
    · rw [fx,zero_mul]
    rw [clear (live x fx) hj,mul_zero]
  intro v hv y
  have w := d.extend _ old f' hu hv y
  simp only [read_val,col_cat,run_cat,Function.comp_apply] at w ⊢
  exact w

end Cerny189.Follow
