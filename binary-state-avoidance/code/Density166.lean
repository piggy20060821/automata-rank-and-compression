/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AllSizes166
public import Threshold166
public import AllAvoid166

/-!
# Polynomially superlinear avoidance on a prescribed fraction of a binary automaton
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical
variable {m V t k n h b L : ℕ}

open Cerny104

/-- All powers and the logarithm in the numerical claims are over the natural numbers. -/
structure Profile {Q : Type} [Fintype Q] (δ : Bool → Q → Q)
    (B : Finset Q) (b n : ℕ) : Prop where
  order : Fintype.card Q = n
  count : n*(b-1) ≤ b*B.card
  route : ∀ x y, ∃ w, run δ w x = y
  pairs : ∀ x y, ∃ w : List Bool, 2*w.length ≤ 3*n ∧ run δ w x = run δ w y
  reset : ∃ w : List Bool, w.length ≤ (n-1)^2 ∧ ∃ z, ∀ x, run δ w x = z
  lower : ∀ w : List Bool, (∃ z, ∀ x, run δ w x = z) → n^2 ≤ 18*b*w.length
  avoid : ∀ y ∈ B, ∃ w : List Bool, ∀ x, run δ w x ≠ y
  upper : ∀ y, ∃ w : List Bool, w.length^2 ≤ n^3 ∧ ∀ x, run δ w x ≠ y
  slow : ∀ y ∈ B, ∀ w : List Bool, (∀ x, run δ w x ≠ y) →
    n^3 ≤ (640*b)^3 * Nat.log 2 n * w.length^2

theorem Geometry.upper_price (g : Geometry b n V m L) {d : ℕ}
    (a : d ≤ 2*V*(19*m+2)+18*m+L+1) : d^2 ≤ n^3 := by
  have i : 16 ≤ m := (Nat.mul_self_le_mul_self g.side).trans g.square.ge
  have j := g.size
  have e : 2*(19*m+2) ≤ n := by omega
  have h : d ≤ V*n+n := by
    have x := Nat.mul_le_mul_left V e
    rw [← mul_assoc, mul_comm V 2] at x
    omega
  have u : (V+1)*(V+1) ≤ n := by
    have := g.square
    nlinarith
  calc d^2 ≤ (V*n+n)^2 := Nat.pow_le_pow_left h 2
       _ = (V+1)*(V+1)*n^2 := by ring
       _ ≤ n*n^2 := Nat.mul_le_mul_right _ u
       _ = n^3 := by ring

theorem profile [NeZero m] [NeZero L] (g : Geometry b n V m L) :
    ∃ (δ : Bool → State m L → State m L) (B : Finset (State m L)), Profile δ B b n := by
  have u := g.basics
  obtain ⟨σ,Y,hy,_,hg⟩ := all_orders g.square g.side u.2.2.1 u.2.2.2.1
  let δ := act σ.val Y L
  let B := univ.image (q m : Fin L → State m L)
  have count : B.card = L := by
    unfold B
    rw [card_image_of_injective _ (show Function.Injective (q m : Fin L → State m L) from
      fun _ _ e ↦ Sum.inl.inj e),card_univ,Fintype.card_fin]
  have eq : Fintype.card (State m L) = n := (state_card _ _).trans g.size.symm
  obtain ⟨w,l,z,e⟩ := reset_cerny L σ.val hy
  rw [eq] at l
  refine ⟨δ,B,eq,by rw [count];exact u.2.2.2.2.2.1,connected _ hy,?_,⟨w,l,z,e⟩,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨v,h,f⟩ := linear_pair σ.val hy x y
    exact ⟨v,(Nat.mul_le_mul_left 2 h).trans u.2.2.2.2.2.2,f⟩
  · rintro v ⟨z',e'⟩
    exact g.reset_price (reset_lower z' e')
  · intro y hy'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
    obtain ⟨v,p⟩ := connected σ.val hy z (G L (0 : RingPos m))
    refine ⟨w++v,fun x ↦ ?_⟩
    unfold δ
    rw [run_cat,Function.comp_apply,e,p]
    exact Sum.inr_ne_inl
  · intro y
    obtain ⟨v,c,f⟩ := avoid_every σ.val hy g.square.le y
    exact ⟨v,g.upper_price c,f⟩
  · intro y hy' v f
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy'
    apply g.avoid_price
    by_contra! bad
    obtain ⟨x,r⟩ := all_pins σ.property hg v bad i
    exact f x r

/-- There is one automaton for all the protected states and all the avoiding words. -/
theorem dense_avoidance (b n : ℕ) (p : 2 ≤ b) (a : 640*b ≤ n) :
    ∃ (Q : Type) (_ : Fintype Q) (δ : Bool → Q → Q) (B : Finset Q), Profile δ B b n := by
  obtain ⟨V,m,L,g⟩ := shape b n p a
  have : NeZero m := ⟨g.basics.1.ne'⟩
  have : NeZero L := ⟨g.basics.2.1.ne'⟩
  exact ⟨State m L,inferInstance,profile g⟩

#print axioms dense_avoidance

end Cerny166
