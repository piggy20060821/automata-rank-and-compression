/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import PrimePowers
public import Mathlib.Data.Finset.Powerset

/-!
# Two systems of incidence columns for uniform subsets
-/

@[expose] public section

namespace ThreeRead

open Finset
open scoped Fin.CommRing Fin.NatCast

variable {I U : Type*} [Fintype U] [DecidableEq U] (J : I → Finset U)

abbrev Slice (U : Type*) [Fintype U] (k : ℕ) :=
  Option ↥(powersetCard k (univ : Finset U))

theorem slice_size (U : Type*) [Fintype U] (k : ℕ) :
    Fintype.card (Slice U k) = (Fintype.card U).choose k + 1 := by
  rw [Fintype.card_option, Fintype.card_coe, card_powersetCard, card_univ]

def layer (p k : ℕ) [NeZero p] : Slice U k → I → Fin p
  | none, _ => 1
  | some s, i => if s.val ⊆ J i then 1 else 0

variable (p k : ℕ) [NeZero p]

theorem layer_one : Fits (layer J p k) (fun _ ↦ 1) := by
  refine ⟨fun s ↦ if s = none then 1 else 0, fun i ↦ ?_⟩
  simp [eval, layer]

theorem inter_count (X Y : Finset U) :
    (∑ S ∈ powersetCard k (univ : Finset U),
      (if S ⊆ Y then 1 else 0 : Fin p) * (if S ⊆ X then 1 else 0 : Fin p)) =
        ((X ∩ Y).card.choose k : Fin p) := by
  have he : {S ∈ powersetCard k (univ : Finset U) | S ⊆ X ∩ Y} =
      powersetCard k (X ∩ Y) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
  calc
    _ = ∑ S ∈ powersetCard k (univ : Finset U), (if S ⊆ X ∩ Y then 1 else 0 : Fin p) := by
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases h : S ⊆ Y <;> simp [h, subset_inter_iff]
    _ = _ := by rw [sum_boole, he, card_powersetCard]

theorem layer_comb (j : I) :
    Fits (layer J p k) (fun i ↦ ((J i ∩ J j).card.choose k : Fin p)) := by
  let c : Slice U k → Fin p
    | none => 0
    | some s => if s.val ⊆ J j then 1 else 0
  refine ⟨c, fun i ↦ ?_⟩
  rw [eval, Fintype.sum_option]
  simp only [c, layer, zero_mul, zero_add]
  exact (sum_attach (powersetCard k univ)
    (fun S ↦ (if S ⊆ J j then 1 else 0 : Fin p) * (if S ⊆ J i then 1 else 0 : Fin p))).trans
      (inter_count p k _ _)

def control (P : ℕ) (i j : I) : Bool := decide (¬ P ∣ (J i ∩ J j).card + 1)

theorem layer_control (hp : p.Prime) (e : ℕ) (j : I) :
    Fits (layer J p (p^e - 1))
      (fun i ↦ if control J (p^e) i j then 1 else 0) := by
  refine ((layer_one J p _).sub (layer_comb J p _ j)).map (fun i ↦ ?_)
  simp only [flip hp, control, decide_eq_true_eq]
  split <;> simp_all

end ThreeRead
