/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sample188

/-!
# Finite sign lists preserve small classes on every physical section
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

variable {U : I → Finset Q} {j : Fin K → I} {f : Q → Q} {x y : Q}

def bit (Y : Finset Q) (x : Q) : Bool := decide (x ∈ Y)

def sign (Y : Finset Q) (a : Q × Bool) : Bool :=
  if a.2 then bit Y a.1 else !(bit Y a.1)

def cuts (U : I → Finset Q) (i : I) : Finset ((Q × Bool) × (Q × Bool)) :=
  univ.filter fun t ↦ sign (U i) t.1 ≠ sign (U i) t.2

def dist (π : I → ℝ) (U : I → Finset Q) (a b : Q × Bool) :=
  hit π (cuts U) (a,b)

def ball (P : Finset Q) (π : I → ℝ) (U : I → Finset Q) (η : ℝ) (a : Q × Bool) :=
  (P ×ˢ (univ : Finset Bool)).filter fun b ↦ dist π U a b < η

def reflects (π : I → ℝ) (U : I → Finset Q) (η : ℝ) (j : Fin K → I) : Prop :=
  ∀ a b, (∀ h, sign (U (j h)) a = sign (U (j h)) b) → dist π U a b < η

theorem sample (hp : Law π) (small : η ≤ 1)
    (budget : (2 * (Fintype.card Q : ℝ))^2 * (1-η)^K < 1) (U : I → Finset Q) :
    ∃ j : Fin K → I, reflects π U η j := by
  let T := univ.filter fun t : ((Q × Bool) × (Q × Bool)) ↦ η ≤ dist π U t.1 t.2
  have a : (T.card : ℝ) ≤ (2 * (Fintype.card Q : ℝ))^2 := by
    apply (Nat.cast_le.mpr (card_le_univ T)).trans
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
    push_cast
    exact le_of_eq (by ring)
  have each (x) (hx : x ∈ T) : η ≤ hit π (cuts U) x := (mem_filter.mp hx).2
  obtain ⟨j,hj⟩ := cover hp small each
    ((mul_le_mul_of_nonneg_right a (pow_nonneg (sub_nonneg.mpr small) K)).trans_lt budget)
  refine ⟨j,fun a b eq ↦ ?_⟩
  by_contra! h
  obtain ⟨k,hm⟩ := hj (a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact (mem_filter.mp hm).2 (eq k)

def parallel (σ : Q → Fin K → Bool) (x y : Q) : Prop :=
  ∃ b : Bool, ∀ h, σ x h = if b then σ y h else !(σ y h)

def piece (R : Finset Q) (σ : Q → Fin K → Bool) (x : Q) :=
  R.filter (fun y ↦ parallel σ x y)

theorem restrict_size (separate : reflects π U η j)
    (small : ∀ a : Q × Bool, a.1 ∈ P → (ball P π U η a).card ≤ M)
    (section_in : ∀ x ∈ R, f x ∈ P) (inj : Set.InjOn f R) (hx : x ∈ R) :
    (piece R (fun y h ↦ bit (U (j h)) (f y)) x).card ≤ M := by
  let σ (y : Q) (h : Fin K) := bit (U (j h)) (f y)
  have h (y : Q) : ∃ b : Bool, y ∈ piece R σ x →
      ∀ i, σ x i = if b then σ y i else !(σ y i) := by
    by_cases m : y ∈ piece R σ x
    · obtain ⟨b,hb⟩ := (mem_filter.mp m).2
      exact ⟨b,fun _ ↦ hb⟩
    · exact ⟨false,fun l ↦ (m l).elim⟩
  choose b hb using h
  refine le_trans (card_le_card_of_injOn (fun y ↦ (f y,b y)) ?_ ?_) (small (f x,true)
    (section_in x hx))
  · intro y hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨section_in y (mem_filter.mp hy).1,mem_univ _⟩,
      separate _ _ ?_⟩
    intro i
    simpa only [sign,ite_true] using hb y hy i
  · intro y hy z hz e
    exact inj (mem_filter.mp hy).1 (mem_filter.mp hz).1 (congrArg Prod.fst e)

#print axioms sample
#print axioms restrict_size

end Cerny188.Charts
