/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Threshold166
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Prepending an inactive block and an inexpensive rotation
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104 Finset

variable {m : ℕ} [NeZero m] {Y B : Finset (Fin m)}

def drive (m : ℕ) [NeZero m] : RingPos m := Fin.ofNat (20 * m) (18 * m + 1)

theorem drive_val (m : ℕ) [NeZero m] : (drive m).val = 18 * m + 1 := by
  have hm := NeZero.pos m
  exact Nat.mod_eq_of_lt (by omega)

theorem drive_read (j : Fin m) : Reads (drive m) j ↔ j ≠ 0 := by
  have h : j = 0 ↔ j.val = 0 := ⟨fun e ↦ by rw [e]; rfl, fun e ↦ Fin.ext e⟩
  rw [Reads, drive_val, ne_eq, h]
  split <;> omega

def available (Y : Finset (Fin m)) : Finset (Fin m) :=
  univ.filter (fun i ↦ i + shift (drive m) ∉ Y.erase 0)

theorem available_card (Y : Finset (Fin m)) :
    (available Y).card + (Y.card - 1) ≤ m := by
  have hc : (available Y).card ≤ (Y.erase 0)ᶜ.card := by
    refine card_le_card_of_injOn (fun i ↦ i + shift (drive m)) ?_ ?_
    · exact fun _ hi ↦ mem_compl.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ he ↦ add_right_cancel he
  rw [card_compl, Fintype.card_fin] at hc
  have hl := card_le_univ Y
  rw [Fintype.card_fin] at hl
  by_cases h : 0 ∈ Y
  · rw [card_erase_of_mem h] at hc
    omega
  · rw [erase_eq_of_notMem h] at hc
    omega

def forward (σ : Equiv.Perm (Fin m)) (i : Fin m) : Fin m :=
  let j := i + shift (drive m)
  if j = 0 then j else σ.symm j

def pull (σ : Equiv.Perm (Fin m)) (Y B : Finset (Fin m)) (d : Fin m) :=
  (available Y).filter (fun i ↦ forward σ i + d ∈ B)

/-- A rotation with small preimage exists even though the map before it can fold. -/
theorem rotate_small (σ : Equiv.Perm (Fin m)) (Y B : Finset (Fin m)) :
    ∃ d : Fin m, (pull σ Y B d).card * m ≤ (available Y).card * B.card := by
  have hsum : ∑ d : Fin m, (pull σ Y B d).card ≤ (available Y).card * B.card := by
    calc
      _ = ∑ d : Fin m, ∑ i ∈ available Y, if forward σ i + d ∈ B then 1 else 0 := by
        apply sum_congr rfl
        intro d _
        rw [sum_boole, Nat.cast_id]
        rfl
      _ = ∑ i ∈ available Y, ∑ d : Fin m, if forward σ i + d ∈ B then 1 else 0 :=
        sum_comm
      _ ≤ ∑ _i ∈ available Y, B.card := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [sum_boole, Nat.cast_id]
        refine card_le_card_of_injOn (fun d ↦ forward σ i + d) ?_ ?_
        · exact fun _ hd ↦ (mem_filter.mp hd).2
        · exact fun _ _ _ _ he ↦ add_left_cancel he
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  have hle : ∑ d : Fin m, (pull σ Y B d).card * m ≤
      ∑ _d : Fin m, (available Y).card * B.card := by
    rw [← sum_mul, sum_const, Nat.nsmul_eq_mul, card_fin, Nat.mul_comm m]
    exact Nat.mul_le_mul_right m hsum
  obtain ⟨d, -, hd⟩ := exists_le_of_sum_le univ_nonempty hle
  exact ⟨d, hd⟩

def probe (d : Fin m) := block (18 * m + 1) ++ block d.val

omit [NeZero m] in
theorem probe_length (d : Fin m) : (probe d).length ≤ 19 * m + 2 := by
  rw [probe, List.length_append, block_length, block_length]
  omega

variable {L : ℕ} [NeZero L] {σ : Equiv.Perm (Fin m)} {w : List Bool}

theorem Core.probe_stays {x : State m L} (hx : Core x) (d : Fin m) :
    Core (run (act σ Y L) (probe d) x) := by
  rw [probe, run_cat, Function.comp_apply]
  have h₁ : (18 * m + 1) % (20 * m) ≠ 18 * m := by
    have := drive_val m
    change (18 * m + 1) % (20 * m) = _ at this
    omega
  have h₂ : d.val % (20 * m) ≠ 18 * m := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact (hx.inactive h₁).inactive h₂

theorem cheap_anchor (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (i d : Fin m) :
    run (act σ Y L) (block d.val) (Oa L i) = Oa L (i + d) := by
  let u := Fin.ofNat (20 * m) d.val
  have hu : u.val = d.val := Nat.mod_eq_of_lt (by omega)
  have hs : shift u = d := by
    apply Fin.ext
    rw [shift, Fin.val_ofNat, hu, Nat.mod_eq_of_lt d.isLt]
  have hn : ¬ Reads u (i + d) := by
    intro h
    have := (read_expensive u (i + d) h).1
    omega
  rw [block_Oa]
  change (if Reads u (i + shift u) then
    if i + shift u ∈ Y then q m 0 else Oa L (σ.symm (i + shift u))
    else Oa L (i + shift u)) = _
  simp only [hs, hn, ite_false]

theorem probe_anchor (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (i d : Fin m) :
    Core (run (act σ Y L) (probe d) (Oa L i)) ∨
    (i ∈ available Y ∧ run (act σ Y L) (probe d) (Oa L i) = Oa L (forward σ i + d)) := by
  let j := i + shift (drive m)
  rw [probe, run_cat, Function.comp_apply, block_Oa]
  change Core (run (act σ Y L) (block d.val)
    (if Reads (drive m) j then if j ∈ Y then q m 0 else Oa L (σ.symm j) else Oa L j)) ∨
    (i ∈ available Y ∧ run (act σ Y L) (block d.val)
      (if Reads (drive m) j then if j ∈ Y then q m 0 else Oa L (σ.symm j) else Oa L j) = _)
  by_cases hj : j ∈ Y.erase 0
  · obtain ⟨hne, hy⟩ := mem_erase.mp hj
    left
    have hread := (drive_read j).mpr hne
    simp only [hread, hy, ite_true, block_q]
    exact core_next _
  right
  refine ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, ?_⟩
  change _ = Oa L ((if j = 0 then j else σ.symm j) + d)
  by_cases h : j = 0
  · simp only [drive_read, h, ne_eq, not_true_eq_false, ite_false, ite_true, cheap_anchor]
  have hy : j ∉ Y := fun hy ↦ hj (mem_erase.mpr ⟨h, hy⟩)
  simp only [drive_read, h, ne_eq, hy, ite_true, ite_false, not_false_eq_true, cheap_anchor]

#print axioms rotate_small
#print axioms probe_anchor

end Cerny166.Pressure
