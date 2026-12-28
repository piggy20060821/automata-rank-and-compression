/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Quarter169

/-!
# A common continuation at a controlled mean rank price
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

/-- The best attained score for an arbitrary finite collection of output patterns.
The alphabet is not required to be finite. -/
theorem cheapest {Z : Type*} [Fintype Z] (pattern : List A → Z) (score : Z → ℝ)
    (pos : 0 ≤ θ) :
    ∃ v : List A, ∀ u : List A,
      score (pattern v) + θ * v.length ≤ score (pattern u) + θ * u.length := by
  have shortest (z : Z) : ∃ v, ∀ u, pattern u = z →
      pattern v = z ∧ (v : List A).length ≤ (u : List A).length := by
    by_cases h : ∃ t : ℕ, ∃ u : List A, pattern u = z ∧ u.length = t
    · obtain ⟨v,hv,hc⟩ := Nat.find_spec h
      exact ⟨v,fun u hu ↦ ⟨hv,hc.le.trans (Nat.find_min' h ⟨u,hu,rfl⟩)⟩⟩
    exact ⟨[],fun u hu ↦ (h ⟨_,u,hu,rfl⟩).elim⟩
  choose U ok using shortest
  let val (z : Z) := score (pattern (U z)) + θ * (U z).length
  obtain ⟨z,_,hz⟩ := exists_min_image univ val ⟨pattern [],mem_univ _⟩
  refine ⟨U z,fun u ↦ (hz (pattern u) (mem_univ _)).trans ?_⟩
  unfold val
  obtain ⟨ha,hb⟩ := ok _ u rfl
  rw [ha]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) pos) _

/-- Uniform rank loss at a prescribed rate. -/
def Hard (δ : A → Q → Q) (X : Finset Q) (γ : ℝ) : Prop :=
  ∀ u : List A, (X.card : ℝ) - (go δ X u).card ≤ γ * u.length

/-- The same condition imposed on a common continuation for a family of real images. -/
def Stable (δ : A → Q → Q) (π : I → ℝ) (Y : I → Finset Q) (θ : ℝ) : Prop :=
  ∀ u : List A, avg π (fun i ↦ ((Y i).card : ℝ) - (go δ (Y i) u).card) ≤ θ * u.length

theorem choose_hard (δ : A → Q → Q) (pos : 0 ≤ γ) :
    ∃ v, Hard δ (out δ v) γ ∧ ∀ u : List A,
      ((out δ v).card : ℝ) + γ * v.length ≤ (out δ u).card + γ * u.length := by
  obtain ⟨v,h⟩ := cheapest (out δ) (fun Z ↦ (Z.card : ℝ)) pos
  refine ⟨v,fun u ↦ ?_,h⟩
  have q := h (v++u)
  rw [out_append,List.length_append,Nat.cast_add] at q
  linarith only [q]

/-- Equations (3) and (4). The same deterministic word is used in every branch.
The initial price is paid once, the price of later actions is proportional only to
their own length. -/
theorem after (hp : Law π) (cost : ∀ i, (W i).length ≤ B)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (more : γ < θ) :
    ∃ v : List A, (θ-γ)*v.length ≤ γ*B ∧
      Stable δ π (fun i ↦ go δ X (W i ++ v)) θ := by
  let Z := fun v i ↦ go δ X (W i ++ v)
  let val := fun Y : I → Finset Q ↦ avg π (fun i ↦ ((Y i).card : ℝ))
  obtain ⟨v,h⟩ := cheapest Z val (pos.trans more.le)
  refine ⟨v,?_,fun u ↦ ?_⟩
  · have hn := hp.mono (r := fun _ ↦ (X.card : ℝ) - γ * ((B : ℝ) + v.length))
        (s := fun i ↦ ((Z v i).card : ℝ)) fun i ↦ by
          have q := hard (W i ++ v)
          rw [List.length_append,Nat.cast_add] at q
          unfold Z
          linarith only [q,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost i) :
            ((W i).length : ℝ) ≤ B) pos]
    have hm := hp.mono (r := fun i ↦ ((Z [] i).card : ℝ))
      (s := fun _ ↦ (X.card : ℝ)) fun i ↦ Nat.cast_le.mpr (go_le ..)
    rw [hp.constant] at hn hm
    have q := h []
    simp only [List.length_nil,Nat.cast_zero,mul_zero,add_zero,val] at q
    linarith only [hn,hm,q]
  · have q := h (v++u)
    simp only [Z,val,go_append,List.length_append,Nat.cast_add] at q
    rw [avg_sub]
    simp only [go_append]
    linarith only [q]

#print axioms choose_hard
#print axioms after

end Cerny174.Events
