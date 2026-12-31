/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkLifts179

/-!
# Bounded finite menus of genuine input words
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {I : Type*} [Fintype I] {η ξ : Law A} {q : I → ℝ} {U : I → List A}
    {k l : List A → ℝ}

def batch (q : I → ℝ) (U : I → List A) : Law A := ∑ i, q i • atom (U i)

theorem batch_val (q : I → ℝ) (U : I → List A) (k : List A → ℝ) :
    batch q U k = ∑ i, q i * k (U i) := by
  simp only [batch,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,atom_eval]

structure Bounded (η : Law A) (L a : ℝ) : Prop where
  gen : Generated η
  amount : η 1 ≤ a
  clock : cost η ≤ a*L

theorem bounded_batch (nn : 0 ≤ q) (tot : ∑ i, q i ≤ 1) (lim : ∀ i, ((U i).length:ℝ) ≤ L)
    (lp : 0 ≤ L) : Bounded (batch q U) L 1 := by
  constructor
  · exact Generated.sum _ _ fun i _ ↦ Generated.scale _ (nn i) (.pure _)
  · rw [batch_val]; simpa using tot
  rw [cost,batch_val]
  have h := sum_le_sum (s:=univ) fun i _ ↦ mul_le_mul_of_nonneg_left (lim i) (nn i)
  rw [← sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right tot lp)

theorem Bounded.add (l : Bounded η L a) (r : Bounded ξ L b) :
    Bounded (η+ξ) L (a+b) where
  gen := l.gen.add r.gen
  amount := add_le_add l.amount r.amount
  clock := by rw [add_mul]; exact add_le_add l.clock r.clock

theorem batch_lower (q : I → ℝ) (U : I → List A) (k : List A → ℝ)
    (nn : 0 ≤ q) (kv : ∀ i, 0 ≤ k (U i)) : 0 ≤ batch q U k := by
  rw [batch_val]
  exact sum_nonneg fun i _ ↦ mul_nonneg (nn i) (kv i)

theorem combined5 {A₁ A₂ A₃ A₄ A₅ : Law A} (f : List A → ℝ)
    (a : Generated A₁) (b : Generated A₂) (c : Generated A₃)
    (d : Generated A₄) (e : Generated A₅) (p : ∀ u, 0 ≤ f u) :
    let y := (A₁+A₂+A₃+A₄+A₅) f
    A₁ f ≤ y ∧ A₂ f ≤ y ∧ A₃ f ≤ y ∧ A₄ f + A₅ f ≤ y := by
  have h₁ := a.nn p
  have h₂ := b.nn p
  have h₃ := c.nn p
  have h₄ := d.nn p
  have h₅ := e.nn p
  simp only [LinearMap.add_apply]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Generated.cost_nn (h : Generated η) : 0 ≤ cost η := h.nn fun _ ↦ Nat.cast_nonneg _

#print axioms bounded_batch

end Cerny179.Mark
