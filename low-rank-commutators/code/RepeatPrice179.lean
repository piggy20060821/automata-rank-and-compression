/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RepeatPairs179

/-!
# Pricing all revisits with the largest mass on the selected orbit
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

def overlapWeight (a : Q → Q) (g : Q → ℝ) (S : Finset Q) (j : ℕ) :=
  ∑ z ∈ S, if a^[j] z ∈ S then g z else 0

omit [Fintype Q] in
theorem repeat_price {a : Q → Q}
    (ord : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → forward a n z y ∨ forward a n y z)
    (nn : 0 ≤ g) (pe : 0 ≤ e) (cap : ∀ z ∈ S, g z ≤ e)
    (price : ∀ j < n, overlapWeight a g S (j+1) ≤ C) :
    (∑ z ∈ S, g z)^2 ≤ (∑ z ∈ S, g z)*e + 2*(n:ℝ)*C*e := by
  have a0 : (∑ z ∈ S,g z*g z) ≤ (∑ z ∈ S,g z)*e := by
    rw [sum_mul]
    exact sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_left (cap z hz) (nn _)
  have a1 : (∑ z ∈ S,∑ y ∈ walks a n z S,g z*g y) ≤ n*C*e := by
    apply (sum_le_sum (s:=S) fun x _ ↦ orbit_repeat (a:=a) S nn pe cap n x).trans
    rw [sum_comm, mul_assoc, ← nsmul_eq_mul, ← card_range n, ← sum_const,card_range]
    apply sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_right (price j (mem_range.mp hj)) pe
    simpa only [overlapWeight,sum_mul,ite_mul,zero_mul] using h
  rw [mul_assoc 2, mul_assoc 2, mul_assoc (n:ℝ)]
  exact (pair_count ord nn).trans
    (add_le_add a0 (mul_le_mul_of_nonneg_left (by rwa [← mul_assoc]) (by norm_num)))

omit [Fintype Q] [DecidableEq Q] in
theorem line_order {a : Q → Q} {x : Q}
    (path : ∀ z ∈ S, ∃ l < n, a^[l] x = z) :
    ∀ z ∈ S, ∀ y ∈ S, z ≠ y → forward a n z y ∨ forward a n y z := by
  intro z hz y hy ne
  obtain ⟨l,lt,rfl⟩ := path z hz
  obtain ⟨k,kt,rfl⟩ := path y hy
  rcases lt_trichotomy l k with h|h|h
  · left
    exact ⟨k-l-1,by omega,by rw [← iterate_add_apply,show k-l-1+1+l=k by omega]⟩
  · exact (ne (by rw [h])).elim
  right
  exact ⟨l-k-1,by omega,by rw [← iterate_add_apply,show l-k-1+1+k=l by omega]⟩

#print axioms repeat_price
#print axioms line_order

end Cerny179.Priced
