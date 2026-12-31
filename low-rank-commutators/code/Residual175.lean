/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Jensen175

/-!
# Integer residuals and an actual short list witnessing every missing column
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

/-- The tested deviation from unit mass at a physical output. -/
def error (δ : A → Q → Q) (w : List A) (g : Q → ℝ) (y : Q) := act δ w g y - 1

/-- A grid of step 1/k. -/
def OnGrid (k : ℕ) (g : Q → ℝ) : Prop := ∀ x, ∃ j : ℤ, (k:ℝ)*g x = j

theorem OnGrid.push (h : OnGrid k g) (δ : A → Q → Q) (w : List A) :
    OnGrid k (act δ w g) := by
  choose j hj using h
  intro y
  refine ⟨∑ x, if run δ w x = y then j x else 0,?_⟩
  rw [act_apply,mul_sum,Int.cast_sum]
  exact sum_congr rfl fun x _ ↦ by split <;> simp [hj]

theorem OnGrid.large (h : OnGrid k g) (hk : 0 < k) (ne : error δ w g y ≠ 0) :
    1 ≤ (k:ℝ)*|error δ w g y| := by
  obtain ⟨j,m⟩ := h.push δ w y
  have a : (k:ℝ)*error δ w g y = ((j-(k:ℤ):ℤ) : ℝ) := by
    simp only [error,mul_sub,mul_one,m,Int.cast_sub,Int.cast_natCast]
  have p : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have b : j - k ≠ 0 := by
    intro z
    rw [z,Int.cast_zero] at a
    exact mul_ne_zero p.ne' ne a
  have c : (1:ℝ) ≤ ((|j-(k:ℤ)|:ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs b
  rwa [Int.cast_abs,← a,abs_mul,abs_of_pos p] at c

/-- This functional vanishes on exactly the rows of the correct load-to-mass ratio. -/
def unitTest (δ : A → Q → Q) (w : List A) (y : Q) (m : ℝ) : (Q → ℝ) →ₗ[ℝ] ℝ where
  toFun f := m * act δ w f y - mass f
  map_add' f g := by rw [map_add,Pi.add_apply,mass_add]; ring
  map_smul' a f := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,mass_smul,RingHom.id_apply]
    ring

theorem missed (fr : Frame δ g S) (mg : 0 < mass g) (empty : y ∉ out δ (z++w)) :
    ∃ v ∈ S, error δ (v++w) g y ≠ 0 := by
  by_contra! all
  have le : rows δ g S ≤ LinearMap.ker (unitTest δ w y (mass g)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,m,rfl⟩
    change mass g * act δ w (act δ v g) y - mass (act δ v g) = 0
    rw [← act_cat,mass_act,sub_eq_zero.mp (all v m),mul_one,sub_self]
  have eq : mass g * act δ w (act δ z g) y - mass (act δ z g) = 0 :=
    le (fr.sees z)
  have fail : act δ (z++w) g y = 0 := by
    rw [act_apply]
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (fun e ↦ empty (mem_go.mpr ⟨x,hx,e⟩))
  rw [← act_cat,fail,mass_act] at eq
  exact mg.ne (by linarith)

theorem detect (fr : Frame δ g S) (mg : 0 < mass g)
    (h : OnGrid k g) (hk : 0 < k) (empty : y ∉ out δ (z++w)) :
    ∃ v ∈ S, 1 ≤ (k:ℝ) * |error δ (v++w) g y| := by
  obtain ⟨v,m,n⟩ := missed fr mg empty
  exact ⟨v,m,h.large hk n⟩

#print axioms detect

end Cerny175.Grid
