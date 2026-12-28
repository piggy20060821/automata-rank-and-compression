/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import SignedTriples
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of coordinate functions

Instead of quotienting presentations by multilinear reductions, use the
actual span on message inputs. A bounded list still generates each level.
-/

@[expose] public section

namespace ThreeRead

open Finset ThreeRead.TreeGate
open scoped Fin.CommRing

section Linear

variable {I B F : Type*} [Fintype B] [CommRing F]

def eval (v : B → I → F) (c : B → F) (i : I) : F := ∑ z, c z * v z i

def Fits (v : B → I → F) (f : I → F) : Prop := ∃ c, ∀ i, eval v c i = f i

def pair (v : B → I → F) (z : B × B) (i : I) : F := v z.1 i * v z.2 i

variable {v : B → I → F} {f g : I → F}

theorem Fits.add (h : Fits v f) (k : Fits v g) : Fits v (fun i ↦ f i + g i) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  refine ⟨fun z ↦ x z + y z, fun i ↦ ?_⟩
  simp only [← h, ← k]
  simp only [eval, add_mul, sum_add_distrib]

theorem Fits.sub (h : Fits v f) (k : Fits v g) : Fits v (fun i ↦ f i - g i) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  refine ⟨fun z ↦ x z - y z, fun i ↦ ?_⟩
  simp only [← h, ← k]
  simp only [eval, sub_mul, sum_sub_distrib]

theorem Fits.scale (h : Fits v f) (a : F) : Fits v (fun i ↦ f i * a) := by
  obtain ⟨x,h⟩ := h
  refine ⟨fun z ↦ x z * a, fun i ↦ ?_⟩
  simp only [← h]
  simp only [eval, sum_mul]
  exact sum_congr rfl fun z _ ↦ mul_right_comm _ _ _

theorem Fits.mul (h : Fits v f) (k : Fits v g) : Fits (pair v) (fun i ↦ f i * g i) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  refine ⟨fun z ↦ x z.1 * y z.2, fun i ↦ ?_⟩
  simp only [← h, ← k]
  simp only [eval, pair, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ mul_mul_mul_comm _ _ _ _

theorem Fits.const (one : Fits v (fun _ ↦ 1)) (a : F) : Fits v (fun _ ↦ a) := by
  simpa only [one_mul] using one.scale a

theorem Fits.up (h : Fits v f) (one : Fits v (fun _ ↦ 1)) : Fits (pair v) f := by
  simpa only [mul_one] using h.mul one

theorem Fits.map {r : I → F} (h : Fits v f) (e : ∀ i, f i = r i) : Fits v r :=
  (funext e : f = r) ▸ h

end Linear

abbrev Bit := Fin 2

section Branch

variable {I B : Type*} [Fintype B] {v : B → I → Bit} {f g s : I → Bit}

theorem bit_case : ∀ a b c : Bit, b + a * (c - b) = if a = 0 then b else c := by decide

theorem branch_value (c : Bit) (p : Bit → Bit) :
    p 0 + c * (p 1 - p 0) = p c := by
  rw [bit_case]
  rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) c with h | h
  · simp [h]
  · simp [h]

/-- Select between two functions by a bit in the same span.
The result needs just the paired basis. -/
theorem Fits.branch (hs : Fits v s) (one : Fits v (fun _ ↦ 1))
    (p : Bit → I → Bit) (hp : ∀ c, Fits v (p c)) :
    Fits (pair v) (fun i ↦ p (s i) i) :=
  (((hp 0).up one).add (hs.mul ((hp 1).sub (hp 0)))).map
    (fun i ↦ branch_value (s i) (fun c ↦ p c i))

theorem Fits.two {x y : I → Bit} (hs : Fits v s) (one : Fits v (fun _ ↦ 1))
    (hx : Fits v x) (hy : Fits (pair v) y) (p : Bit → Bit → Bit) :
    Fits (pair (pair v)) (fun i ↦ s i * p (x i) (y i)) :=
  hy.branch (one.up one) (fun b i ↦ s i * p (x i) b) fun b ↦
    hx.branch one (fun a i ↦ s i * p a b) fun a ↦ hs.scale (p a b)

theorem Fits.three {x y z : I → Bit} (hs : Fits v s) (one : Fits v (fun _ ↦ 1))
    (hx : Fits v x) (hy : Fits (pair v) y) (hz : Fits (pair (pair v)) z)
    (p : Bit → Bit → Bit → Bit) :
    Fits (pair (pair (pair v))) (fun i ↦ s i * p (x i) (y i) (z i)) :=
  hz.branch ((one.up one).up (one.up one)) (fun c i ↦ s i * p (x i) (y i) c)
    fun c ↦ hs.two one hx hy (fun a b ↦ p a b c)

end Branch

end ThreeRead
