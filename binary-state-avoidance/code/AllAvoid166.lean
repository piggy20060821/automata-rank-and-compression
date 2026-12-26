/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shrink166

/-!
# An avoidance upper bound for every state in the family
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104 Finset

variable {m L s : ℕ} [NeZero m] [NeZero L] {σ : Equiv.Perm (Fin m)}
    {Y : Finset (Fin m)} {z : State m L}

theorem gate_predecessor (i : Fin L) (hi : 0 < i.val)
    (he : act σ Y L false z = q m i) :
    z = q m (⟨i.val - 1, by omega⟩ : Fin L) := by
  have hne : q m (0 : Fin L) ≠ q m i := by
    intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    change 0 = i.val at this
    omega
  rcases z with j | j | j
  · change next m j = q m i at he
    unfold next at he
    split at he
    · have hv := congrArg Fin.val (Sum.inl.inj he)
      change j.val + 1 = i.val at hv
      exact congrArg (q m) (Fin.ext (by change j.val = i.val - 1; omega))
    · cases he
  · change (if j.val = 18 * m then Oa L 0 else q m 0) = q m i at he
    split at he
    · cases he
    · exact (hne he).elim
  · change (if Window j then if shift j ∈ Y then q m 0 else Oa L (σ.symm (shift j))
      else Oa L (shift j)) = q m i at he
    split at he
    · split at he
      · exact (hne he).elim
      · cases he
    · cases he

theorem chain_origin (i : Fin L)
    (he : run (act σ Y L) (gates i.val) z = q m i) : z = q m 0 := by
  suffices ∀ n (hn : n < L), run (act σ Y L) (gates n) z = q m ⟨n, hn⟩ →
      z = q m 0 from this i.val i.isLt he
  intro n
  induction n with
  | zero => intro _ h; exact h
  | succ n ih =>
    intro hn h
    rw [gates_add, run_cat, Function.comp_apply] at h
    have hp := gate_predecessor (σ := σ) (Y := Y) (z := run (act σ Y L) (gates n) z)
      ⟨n + 1, hn⟩ (Nat.succ_pos _) h
    exact ih (by omega) hp

theorem avoid_pin (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (hs : m ≤ s * s)
    (i : Fin L) :
    ∃ w : List Bool, w.length ≤ 2 * s * (19 * m + 2) + 18 * m + 2 + i.val ∧
      ∀ x, run (act σ Y L) w x ≠ q m i := by
  obtain ⟨w, hw, he⟩ := avoid_zero L σ hy hs
  refine ⟨w ++ gates i.val, by rw [List.length_append, gates_length]; omega, ?_⟩
  intro x hx
  rw [run_cat, Function.comp_apply] at hx
  exact he x (chain_origin i hx)

private theorem rotated_passed (hz : Passed z) (hr : Passed (run (act σ Y L) (ticks m) z)) :
    ∃ i : Fin L, run (act σ Y L) (ticks m) z = q m i := by
  have hm := NeZero.pos m
  have hu : (Fin.ofNat (20 * m) m).val = m := Nat.mod_eq_of_lt (by omega)
  rcases hz with (rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · rw [ticks_G, zero_add] at hr
    rcases hr with (h | ⟨j, h⟩) | ⟨j, h⟩
    · have hv := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h))
      change (Fin.ofNat (20 * m) m).val = 0 at hv
      omega
    · cases h
    · cases h
  · exact ⟨i, ticks_q σ Y i m⟩
  · rw [Oa, ticks_O] at hr
    rcases hr with (h | ⟨j, h⟩) | ⟨j, h⟩
    · cases h
    · cases h
    · have hv := congrArg Fin.val (Sum.inr.inj (Sum.inr.inj h))
      rw [Fin.val_add, hu] at hv
      change (i.val + m) % (20 * m) = j.val at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega

theorem avoid_ring (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m))
    (hz : ¬ ∃ i : Fin L, z = q m i) :
    ∃ w : List Bool, w.length ≤ m + 1 ∧ ∀ x, run (act σ Y L) w x ≠ z := by
  by_cases hp : Passed z
  · refine ⟨false :: ticks m, by rw [List.length_cons, ticks_length], ?_⟩
    intro x h
    rw [run_cons] at h
    subst z
    exact hz (rotated_passed (passes σ Y x) hp)
  · exact ⟨[false], by simp, fun x h ↦ hp (h ▸ passes σ Y x)⟩

/-- The shift model limits the avoidance cost to order m^(3/2) + L on all states. -/
theorem avoid_every (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (hs : m ≤ s * s)
    (z : State m L) :
    ∃ w : List Bool, w.length ≤ 2 * s * (19 * m + 2) + 18 * m + L + 1 ∧
      ∀ x, run (act σ Y L) w x ≠ z := by
  by_cases hz : ∃ i : Fin L, z = q m i
  · obtain ⟨i, rfl⟩ := hz
    obtain ⟨w, hw, he⟩ := avoid_pin σ hy hs i
    exact ⟨w, by omega, he⟩
  · obtain ⟨w, hw, he⟩ := avoid_ring σ Y hz
    exact ⟨w, by omega, he⟩

#print axioms avoid_pin
#print axioms avoid_ring
#print axioms avoid_every

end Cerny166.Pressure
