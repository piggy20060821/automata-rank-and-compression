/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PowerCover179

/-!
# A diffuse mass on one orbit must contribute to later revisits
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

def forward (a : Q → Q) (n : ℕ) (x y : Q) :=
  ∃ j < n, a^[j+1] x = y

def walks (a : Q → Q) (n : ℕ) (z : Q) (S : Finset Q) :=
  S.filter fun x ↦ forward a n z x

omit [Fintype Q] in
theorem pair_count {a : Q → Q}
    (ord : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → forward a n z y ∨ forward a n y z)
    (nn : 0 ≤ g) :
    (∑ z ∈ S, g z)^2 ≤ (∑ z ∈ S, g z*g z) +
      2*(∑ z ∈ S, ∑ y ∈ walks a n z S, g z*g y) := by
  let W (z y : Q) := if forward a n z y then g z*g y else 0
  let U (z y : Q) := if y = z then g z*g z else 0
  have each (z) (hz : z ∈ S) (y) (hy : y ∈ S) :
      g z*g y ≤ U z y + W z y + W y z := by
    have pos (x y : Q) : 0 ≤ W x y := by
      unfold W
      split
      · exact mul_nonneg (nn _) (nn _)
      exact le_rfl
    by_cases same : y = z
    · rw [same,show U z z = g z*g z by simp [U]]
      linarith only [pos z z]
    rw [show U z y = 0 from ite_eq_right same, zero_add]
    rcases ord z hz y hy (Ne.symm same) with h|h
    · rw [show W z y = g z*g y from ite_eq_left h]
      exact le_add_of_nonneg_right (pos _ _)
    rw [show W y z = g y*g z from ite_eq_left h,mul_comm (g y) (g z)]
    exact le_add_of_nonneg_left (pos _ _)
  have bound := sum_le_sum (s:=S) (fun z hz ↦ sum_le_sum (s:=S) (each z hz))
  have eq : (∑ z ∈ S, ∑ y ∈ S, U z y) = ∑ z ∈ S, g z*g z := by
    exact sum_congr rfl (fun z hz ↦ by simp [U,hz])
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at bound
  rw [eq,sum_comm (s:=S) (t:=S) (f:=fun z y ↦ W y z)] at bound
  simp only [walks,sum_filter]
  rw [sq,two_mul,← add_assoc]
  exact bound

omit [Fintype Q] in
theorem orbit_repeat {a : Q → Q} (S : Finset Q) (nn : 0 ≤ g)
    (pe : 0 ≤ e) (cap : ∀ z ∈ S, g z ≤ e) (n : ℕ) (x : Q) :
    (∑ y ∈ walks a n x S, g x*g y) ≤
      ∑ j ∈ range n, if a^[j+1] x ∈ S then g x*e else 0 := by
  let J := (range n).filter fun j ↦ a^[j+1] x ∈ S
  have sub : walks a n x S ⊆ J.image (fun j ↦ a^[j+1] x) := by
    intro y hy
    obtain ⟨hy,j,lt,rfl⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr lt,hy⟩,rfl⟩
  rw [← sum_filter]
  calc
    _ ≤ ∑ _y ∈ walks a n x S, g x*e :=
      sum_le_sum (fun y hy ↦ mul_le_mul_of_nonneg_left
        (cap y (mem_filter.mp hy).1) (nn x))
    _ ≤ _ := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)) (mul_nonneg (nn _) pe)

#print axioms pair_count
#print axioms orbit_repeat

end Cerny179.Priced
