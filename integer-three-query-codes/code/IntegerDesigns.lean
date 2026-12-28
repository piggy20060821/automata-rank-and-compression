/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import SliceTests

/-!
# Integer three-query designs for all finite parameters
-/

@[expose] public section

noncomputable section

namespace ThreeRead

open Finset ThreeRead.TreeGate

variable {I U : Type*} [DecidableEq U] (J : I → Finset U)
    {h : ℕ} (u v : ℕ)

theorem separate (size : ∀ i, (J i).card = h) (unique : Function.Injective J)
    (rule : h + 1 = 2^u * 3^v) (i j : I) :
    (control J (2^u) i j || control J (3^v) i j) = true ↔ i ≠ j := by
  simp only [control, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro bad rfl
    rw [inter_self, size, rule] at bad
    exact bad.elim (fun l ↦ l (dvd_mul_right _ _)) (fun r ↦ r (dvd_mul_left _ _))
  · intro diff
    by_contra! both
    have cp := (show Nat.Coprime 2 3 by decide).pow u v
    have hd := cp.mul_dvd_of_dvd_of_dvd both.1 both.2
    rw [← rule] at hd
    have hle : h ≤ (J i ∩ J j).card :=
      Nat.le_of_succ_le_succ (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have li : J i ∩ J j = J i :=
      eq_of_subset_of_card_le inter_subset_left (by rw [size]; exact hle)
    have rj : J i ∩ J j = J j :=
      eq_of_subset_of_card_le inter_subset_right (by rw [size]; exact hle)
    exact diff (unique (li.symm.trans rj))

def lengthCap (d u v : ℕ) : ℕ :=
  cap (d.choose (2^u - 1) + 1) (d.choose (3^v - 1) + 1)

def inputs [Fintype U] (size : ∀ i, (J i).card = h) (unique : Function.Injective J)
    (rule : h + 1 = 2^u * 3^v) :
    Inputs (layer J 2 (2^u - 1)) (layer J 3 (3^v - 1)) where
  one := layer_one J _ _
  other := layer_one J _ _
  a := control J (2^u)
  b := control J (3^v)
  sep := separate J u v size unique rule
  left := layer_control J 2 Nat.prime_two u
  right := layer_control J 3 Nat.prime_three v

theorem from_sets [Fintype U] [DecidableEq I] (size : ∀ i, (J i).card = h)
    (unique : Function.Injective J) (rule : h + 1 = 2^u * 3^v) :
    Available I (lengthCap (Fintype.card U) u v) := by
  have ok := available _ _ (inputs J u v size unique rule)
  rwa [slice_size, slice_size] at ok

theorem integer_designs {d K : ℕ} (rule : h + 1 = 2^u * 3^v) (room : K ≤ d.choose h) :
    Available (Fin K) (lengthCap d u v) := by
  let W := powersetCard h (univ : Finset (Fin d))
  have fit : Fintype.card (Fin K) ≤ Fintype.card ↥W := by
    simpa only [W, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le fit
  have ok := from_sets (fun i ↦ (φ i).val) u v
    (fun i ↦ (mem_powersetCard.mp (φ i).property).2)
    (fun _ _ e ↦ φ.injective (Subtype.ext e)) rule
  rwa [Fintype.card_fin] at ok

end ThreeRead
