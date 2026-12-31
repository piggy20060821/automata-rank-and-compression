/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import ProbeSupply180

/-!
# Transporting a difference of two real readings through an arbitrary suffix
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

open Cerny177.Waves

variable {y i : Q} {t : List A} {h : Q → Q}

def shift (h : Q → Q) (g : Q → ℝ) : Q → ℝ :=
  fun z ↦ ∑ x, if h x = z then g x else 0

theorem arrive (δ : A → Q → Q) (g : Q → ℝ) (h : Q → Q) (v : List A) (y : Q) :
    atCut δ v y ⬝ᵥ shift h g = virtualAt δ h g v y := by
  rw [dotProduct_comm,dotProduct]
  simp only [shift,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (h x) (mem_univ _)]
  · simp [atCut,mul_ite]
  intro z _ ne
  rw [ite_eq_right (Ne.symm ne),zero_mul]

def routeRow (δ : A → Q → Q) (h : Q → Q) (g : Q → ℝ) (t : List A) : Q → ℝ :=
  shift (run δ t ∘ h) g - shift (run δ t) g

theorem evaluate_row (δ : A → Q → Q) (g : Q → ℝ) (h : Q → Q) (t v : List A) (y : Q) :
    atCut δ v y ⬝ᵥ routeRow δ h g t =
      virtualAt δ h g (t++v) y - act δ (t++v) g y := by
  rw [routeRow,dotProduct_sub,arrive,arrive]
  simp only [virtualAt,act_apply,run_cat,Function.comp_apply]

theorem discrepancy (δ : A → Q → Q) (g : Q → ℝ) (h : Q → Q) (t v : List A) (y : Q)
    (nn : 0 ≤ g) (pos : 0 < g i) (hit : run δ (t++v) i = y)
    (dark : ∀ z, run δ (t++v) (h z) ≠ y) : atCut δ v y ⬝ᵥ routeRow δ h g t ≠ 0 := by
  have skip : virtualAt δ h g (t++v) y = 0 :=
    sum_eq_zero fun x _ ↦ ite_eq_right (dark x)
  have yes : 0 < act δ (t++v) g y := by
    rw [act_apply]
    have one : 0 < (if run δ (t++v) i = y then g i else 0) := by rwa [ite_eq_left hit]
    exact one.trans_le (single_le_sum (f:=fun x ↦ if run δ (t++v) x = y then g x else 0)
      (fun x _ ↦ by split; exact nn x; exact le_rfl) (mem_univ i))
  rw [evaluate_row,skip,zero_sub]
  exact neg_ne_zero.mpr yes.ne'

#print axioms discrepancy

end Cerny180.Thin
