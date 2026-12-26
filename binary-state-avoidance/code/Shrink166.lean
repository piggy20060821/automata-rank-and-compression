/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pull166

/-!
# Two phases of shrinking the set of possible anchor origins
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104 Finset

variable {m L s : ℕ} [NeZero m] [NeZero L] {σ : Equiv.Perm (Fin m)}
    {Y B : Finset (Fin m)} {w : List Bool}

/-- No core origin reaches q0. Anchor origins reaching q0 all have index in B. -/
structure Shield (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (L : ℕ) [NeZero L]
    (w : List Bool) (B : Finset (Fin m)) : Prop where
  core : ∀ z, Core z → run (act σ Y L) w z ≠ q m 0
  anchor : ∀ i, run (act σ Y L) w (Oa L i) = q m 0 → i ∈ B

theorem active_shield (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) :
    Shield σ Y L (block (18 * m)) Y := by
  constructor
  · intro z hz
    rcases hz with rfl | ⟨i, rfl⟩
    · rw [active_G]
      intro h
      cases h
    · rw [block_q]
      unfold next
      split
      · intro h
        have hv := congrArg Fin.val (Sum.inl.inj h)
        change i.val + 1 = 0 at hv
        omega
      · intro h
        cases h
  · intro i hi
    by_contra hn
    have hu : (Fin.ofNat (20 * m) (18 * m)).val = 18 * m :=
      Nat.mod_eq_of_lt (by have := NeZero.pos m; omega)
    rw [block_Oa] at hi
    simp only [active_shift hu, add_zero, active_read hu i, hn, ite_true, ite_false] at hi
    cases hi

theorem Shield.push (hw : Shield σ Y L w B) (d : Fin m) :
    Shield σ Y L (probe d ++ w) (pull σ Y B d) := by
  constructor
  · intro z hz
    rw [run_cat, Function.comp_apply]
    exact hw.core _ (hz.probe_stays d)
  · intro i hi
    rw [run_cat, Function.comp_apply] at hi
    rcases probe_anchor (L := L) σ Y i d with hc | ⟨ha, he⟩
    · exact (hw.core _ hc hi).elim
    · rw [he] at hi
      exact mem_filter.mpr ⟨ha, hw.anchor _ hi⟩

theorem Shield.shrink (hw : Shield σ Y L w B) :
    ∃ (v : List Bool) (C : Finset (Fin m)), Shield σ Y L v C ∧
      v.length ≤ w.length + (19 * m + 2) ∧
      C.card * (m + (Y.card - 1)) ≤ B.card * m ∧ C.card ≤ B.card := by
  obtain ⟨d, hd⟩ := rotate_small σ Y B
  let C := pull σ Y B d
  have hlen := probe_length d
  have hstep : C.card * m + B.card * (Y.card - 1) ≤ B.card * m := by
    have he := Nat.mul_le_mul_right B.card (available_card Y)
    rw [Nat.add_mul, Nat.mul_comm (Y.card - 1), Nat.mul_comm m] at he
    exact (Nat.add_le_add_right hd _).trans he
  have hsize : C.card ≤ B.card :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hstep) (NeZero.pos m)
  refine ⟨probe d ++ w, C, hw.push d, by rw [List.length_append]; omega, ?_, hsize⟩
  rw [Nat.mul_add]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsize) _).trans hstep

/-- The iteration is rational-free. Each round contributes one more copy of k-1
times the surviving number of origins. -/
theorem many_shrinks (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (s : ℕ) :
    ∃ (w : List Bool) (B : Finset (Fin m)), Shield σ Y L w B ∧
      w.length ≤ (18 * m + 1) + s * (19 * m + 2) ∧
      B.card * (m + s * (Y.card - 1)) ≤ Y.card * m := by
  induction s with
  | zero => exact ⟨block (18 * m), Y, active_shield σ Y, by simp, by simp⟩
  | succ s ih =>
    obtain ⟨w, B, hw, hlen, hmass⟩ := ih
    obtain ⟨v, C, hv, hvlen, hstep, hsize⟩ := hw.shrink
    refine ⟨v, C, hv, ?_, ?_⟩
    · rw [Nat.succ_mul s]
      omega
    calc
      _ = C.card * (m + (Y.card - 1)) + C.card * (s * (Y.card - 1)) := by
        rw [Nat.succ_mul s, Nat.add_comm (s * (Y.card - 1)), ← Nat.add_assoc,
          Nat.mul_add C.card (m + (Y.card - 1))]
      _ ≤ B.card * m + B.card * (s * (Y.card - 1)) :=
        Nat.add_le_add hstep (Nat.mul_le_mul_right _ hsize)
      _ ≤ _ := by rw [← Nat.mul_add]; exact hmass

theorem Shield.finish (hw : Shield σ Y L w B) (hy : 1 < Y.card) (hsize : B.card ≤ s) :
    ∃ v : List Bool, Shield σ Y L v ∅ ∧ v.length ≤ w.length + s * (19 * m + 2) := by
  induction s generalizing B w with
  | zero =>
    rw [card_eq_zero.mp (by omega : B.card = 0)] at hw
    exact ⟨w, hw, by omega⟩
  | succ s ih =>
    obtain ⟨v, C, hv, hvlen, hstep, hle⟩ := hw.shrink
    have hsmall : C.card ≤ s := by
      by_contra! hgt
      have he : B.card = C.card := by omega
      have hp := Nat.mul_pos (by omega : 0 < C.card) (by omega : 0 < Y.card - 1)
      rw [he, Nat.mul_add] at hstep
      omega
    obtain ⟨u, hu, hulen⟩ := ih hv hsmall
    exact ⟨u, hu, by rw [Nat.succ_mul s]; omega⟩

/-- No restriction on the permutation beyond bijectivity. -/
theorem avoid_zero (L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card)
    (hs : m ≤ s * s) :
    ∃ w : List Bool, w.length ≤ 2 * s * (19 * m + 2) + 18 * m + 2 ∧
      ∀ x, run (act σ Y L) w x ≠ q m 0 := by
  obtain ⟨w, B, hw, hlen, hmass⟩ := many_shrinks (L := L) σ Y s
  have hsize : B.card ≤ s := by
    have hm := NeZero.pos m
    have hs' : 0 < s := by by_contra! he; rw [show s = 0 by omega] at hs; omega
    have h₁ := Nat.mul_le_mul_right (Y.card - 1) hs
    have h₂ := Nat.le_mul_of_pos_left m hs'
    have h₃ : Y.card * m = m + m * (Y.card - 1) := by
      rw [Nat.mul_comm Y.card, Nat.mul_sub]
      have := Nat.le_mul_of_pos_right m (by omega : 0 < Y.card)
      omega
    have h₄ : Y.card * m ≤ s * (m + s * (Y.card - 1)) := by
      rw [h₃, Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add h₂ h₁
    exact Nat.le_of_mul_le_mul_right (hmass.trans h₄) (by omega)
  obtain ⟨v, hv, hvlen⟩ := hw.finish hy hsize
  refine ⟨false :: v, ?_, ?_⟩
  · rw [List.length_cons, Nat.mul_assoc]
    omega
  · intro x
    rw [run_cons]
    rcases passes σ Y x with hc | ⟨i, hi⟩
    · exact hv.core _ hc
    · rw [hi]
      exact fun he ↦ notMem_empty _ (hv.anchor i he)

#print axioms avoid_zero

end Cerny166.Pressure
