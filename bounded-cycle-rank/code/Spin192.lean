/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Protocol192
public import PhysicalCycle191

/-!
# One common exponent uniformly samples each of finitely many cycles
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny191.Two Cerny192.Game

namespace Many

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    {δ : A → Q → Q} {a : List A} {b q : ℕ} {R : I → Finset Q}

/-- A phase on each cycle. -/
abbrev Spin (R : I → Finset Q) := ∀ i, Fin (R i).card

/-- The phases are added before the word acts on any state. -/
def tick [Fintype I] (R : I → Finset Q) (r : Spin R) := ∑ i, (r i).val

def spinStart (live : ∀ i, (R i).Nonempty) : Spin R :=
  fun i ↦ ⟨0, card_pos.mpr (live i)⟩

@[simp] theorem tick_spinStart [Fintype I] (live : ∀ i, (R i).Nonempty) :
    tick R (spinStart live) = 0 := by simp [tick, spinStart]

theorem tick_le [Fintype I] [Fintype Q] [DecidableEq Q] (r : Spin R)
    (apart : ∀ i j, i ≠ j → Disjoint (R i) (R j)) : tick R r ≤ Fintype.card Q := by
  calc
    tick R r ≤ ∑ i, (R i).card := sum_le_sum fun i _ ↦ (r i).isLt.le
    _ = (univ.biUnion R).card := (card_biUnion (fun i _ j _ ne ↦ apart i j ne)).symm
    _ ≤ _ := card_le_univ _

/-- Swapping one coordinate with a fresh phase preserves the uniform finite sum. -/
def swapSpin (R : I → Finset Q) (i : I) :
    Spin R × Fin (R i).card ≃ Spin R × Fin (R i).card where
  toFun z := (Function.update z.1 i z.2, z.1 i)
  invFun z := (Function.update z.1 i z.2, z.1 i)
  left_inv z := by simp
  right_inv z := by simp

variable [Fintype I]

theorem tick_update (i : I) (r : Spin R) (j : Fin (R i).card) :
    tick R (Function.update r i j) =
      (∑ k ∈ univ.erase i, (r k).val) + j.val := by
  unfold tick
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (mem_erase.mp hk).1]

/-- A common exponent has the correct marginal distribution on every cycle. -/
theorem spin_sum {x : Q} {i : I} (cyc : Cycle δ a (R i)) (hx : x ∈ R i) (f : Q → ℝ) :
    (∑ r : Spin R, f (run δ (rep a (tick R r)) x)) * (R i).card =
      (Fintype.card (Spin R) : ℝ) * ∑ t ∈ R i, f t := by
  let value : Spin R → ℝ := fun r ↦ f (run δ (rep a (tick R r)) x)
  have swap := Equiv.sum_comp (swapSpin R i) (fun z ↦ value z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at swap
  have part (r : Spin R) :
      ∑ j : Fin (R i).card, value (Function.update r i j) = ∑ y ∈ R i, f y := by
    let k := ∑ t ∈ univ.erase i, (r t).val
    have same (j : Fin (R i).card) :
        value (Function.update r i j) =
          f (run δ (rep a j.val) (run δ (rep a k) x)) := by
      dsimp only [value, k]
      rw [tick_update, rep_add, run_cat, Function.comp_apply]
    simp only [same]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (run δ (rep a j) (run δ (rep a k) x)))]
    exact cyc.sum (cyc.stable k x hx) f
  change (∑ r : Spin R, ∑ j : Fin (R i).card, value (Function.update r i j)) =
    ∑ r : Spin R, ∑ _j : Fin (R i).card, value r at swap
  simp only [part, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at swap
  rw [mul_comm]
  exact swap.symm

/-- The indicator of a test. -/
def flag [DecidableEq Q] (F : Finset Q) (x : Q) : ℝ := if x ∈ F then 1 else 0

theorem sum_flag [DecidableEq Q] (C F : Finset Q) :
    ∑ x ∈ C, flag F x = ((C ∩ F).card : ℝ) := by
  have eq : C ∩ F = C.filter (fun x ↦ x ∈ F) := by ext; simp
  rw [eq, card_filter, Nat.cast_sum]
  simp only [flag, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

omit [Fintype I] in
theorem freq_pre [Fintype Q] [DecidableEq Q] (δ : A → Q → Q) (R : I → Finset Q)
    (i : I) (w : List A) (F : Finset Q) :
    freq R (pre δ w F) i = ((R i).card : ℝ)⁻¹ * ∑ x ∈ R i, flag F (run δ w x) := by
  unfold freq
  rw [← sum_flag, div_eq_inv_mul]
  simp only [flag, mem_pre]

theorem spin_card_pos (live : ∀ i, (R i).Nonempty) : 0 < (Fintype.card (Spin R) : ℝ) := by
  have : Nonempty (Spin R) := ⟨spinStart live⟩
  exact_mod_cast Fintype.card_pos

theorem spin_freq [DecidableEq Q] {x : Q} {i : I}
    (live : ∀ k, (R k).Nonempty) (cyc : Cycle δ a (R i)) (hx : x ∈ R i) (F : Finset Q) :
    (Fintype.card (Spin R) : ℝ)⁻¹ *
      ∑ r : Spin R, flag F (run δ (rep a (tick R r)) x) = freq R F i := by
  have ci : 0 < ((R i).card : ℝ) := by exact_mod_cast card_pos.mpr (live i)
  unfold freq
  rw [eq_div_iff ci.ne', mul_assoc, spin_sum cyc hx, sum_flag,
    inv_mul_cancel_left₀ (spin_card_pos live).ne']

end Many

end Cerny192
