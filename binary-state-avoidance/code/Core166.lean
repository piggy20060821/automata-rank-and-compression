/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Avoid166

/-!
# Rotating the core and entering it from every outer anchor
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104

variable {m L : ℕ} [NeZero m]

def Core (z : State m L) : Prop := z = G L 0 ∨ ∃ i, z = q m i
def Passed (z : State m L) : Prop := Core z ∨ ∃ i, z = Oa L i

theorem core_next (i : Fin L) : Core (next m i) := by
  unfold next
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

def gates (n : ℕ) : List Bool := List.replicate n false

@[simp] theorem gates_length (n : ℕ) : (gates n).length = n := by simp [gates]
theorem gates_add (i j : ℕ) : gates (i + j) = gates i ++ gates j :=
  List.replicate_add i j false

variable [NeZero L] {σ : Equiv.Perm (Fin m)} {Y : Finset (Fin m)}
    {x y : State m L}

theorem passes (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (x : State m L) :
    Passed (act σ Y L false x) := by
  rcases x with i | i | i
  · exact Or.inl (core_next i)
  · change Passed (if i.val = 18 * m then Oa L 0 else q m 0)
    split
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl (Or.inr ⟨_, rfl⟩)
  · change Passed (if Window i then
      if shift i ∈ Y then q m 0 else Oa L (σ.symm (shift i)) else Oa L (shift i))
    split
    · split
      · exact Or.inl (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

theorem passes_block (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (n : ℕ)
    (x : State m L) : Passed (run (act σ Y L) (block n) x) := by
  rw [block, run_cat, Function.comp_apply]
  exact passes _ _ _

theorem Core.inactive (h : Core x) {n : ℕ} (hn : n % (20 * m) ≠ 18 * m) :
    Core (run (act σ Y L) (block n) x) := by
  rcases h with rfl | ⟨i, rfl⟩
  · simp only [block_G, hn, ite_false]
    exact Or.inr ⟨_, rfl⟩
  · rw [block_q]
    exact core_next _

theorem Core.once (h : Core x) : Core (act σ Y L false x) := by
  have hm := NeZero.pos m
  exact h.inactive (n := 0) (by rw [Nat.zero_mod]; omega)

theorem Core.rotate (h : Core x) (n : ℕ) :
    Core (run (act σ Y L) (gates n) x) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [gates, List.replicate_succ, run_cons]
    exact ih h.once

theorem once_outer_zero (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) :
    act σ Y L false (Oa L 0) = Oa L 0 := by
  have hm := NeZero.pos m
  have hw : ¬ Window (anchor (0 : Fin m)) := by
    change ¬ (18 * m ≤ 0 ∧ 0 < 19 * m)
    omega
  have hz : shift (anchor (0 : Fin m)) = 0 := by
    apply Fin.ext
    exact Nat.zero_mod m
  change (if Window (anchor (0 : Fin m)) then
    if shift (anchor (0 : Fin m)) ∈ Y then q m 0
    else Oa L (σ.symm (shift (anchor (0 : Fin m))))
    else Oa L (shift (anchor (0 : Fin m)))) = _
  simp only [hw, ite_false, hz]

theorem rotate_outer_zero (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (n : ℕ) :
    run (act σ Y L) (gates n) (Oa L 0) = Oa L 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gates, List.replicate_succ, run_cons, once_outer_zero]
    exact ih

theorem core_to_tip (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m))
    (hx : Core x) : ∃ n ≤ L, run (act σ Y L) (gates n) x = G L 0 := by
  rcases hx with rfl | ⟨i, rfl⟩
  · exact ⟨0, Nat.zero_le _, rfl⟩
  refine ⟨L - i.val, by omega, ?_⟩
  suffices ∀ n (j : Fin L), n + j.val = L →
      run (act σ Y L) (gates n) (q m j) = G L 0 from this _ i (by omega)
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [gates, List.replicate_succ, run_cons]
    change run (act σ Y L) (gates n) (next m j) = _
    unfold next
    split
    next h =>
      exact ih ⟨j.val + 1, h⟩ (by simp only; omega)
    next h =>
      rw [show n = 0 by omega]
      rfl

/-- One inactive gate enters the core and permutes all its previous members. -/
theorem enter_anchor (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (i : Fin m) :
    ∃ n, (block n).length ≤ 20 * m ∧ n % (20 * m) ≠ 18 * m ∧
      run (act σ Y L) (block n) (Oa L i) = q m 0 := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne hy i
  let n := 18 * m + j.val - i.val
  have hn : n < 20 * m := by unfold n; omega
  have hm : n % (20 * m) ≠ 18 * m := by
    rw [Nat.mod_eq_of_lt hn]
    have hji : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
    unfold n
    omega
  let u := Fin.ofNat (20 * m) n
  let k := anchor i + u
  have hk : k.val = 18 * m + j.val := by
    unfold k u
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt hn]
    change (i.val + n) % (20 * m) = _
    rw [Nat.mod_eq_of_lt (by unfold n; omega : i.val + n < 20 * m)]
    unfold n
    omega
  have hw : Window k := by unfold Window; omega
  have hr : shift k = j := by
    apply Fin.ext
    rw [shift, Fin.val_ofNat, hk, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  refine ⟨n, by rw [block_length]; omega, hm, ?_⟩
  rw [block, run_cat, Function.comp_apply, Oa, ticks_O]
  change (if Window k then if shift k ∈ Y then q m 0 else Oa L (σ.symm (shift k))
    else Oa L (shift k)) = _
  simp only [hw, ite_true, hr, hj]

theorem drain_one (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (hx : Passed x) :
    ∃ w : List Bool, w.length ≤ 20 * m ∧ Core (run (act σ Y L) w x) ∧
      (∀ z, Core z → Core (run (act σ Y L) w z)) ∧
      (∀ z, Passed z → Passed (run (act σ Y L) w z)) := by
  rcases hx with hc | ⟨i, rfl⟩
  · exact ⟨[], Nat.zero_le _, hc, fun _ hz ↦ hz, fun _ hz ↦ hz⟩
  obtain ⟨n, hn, ha, he⟩ := enter_anchor (L := L) σ hy i
  exact ⟨block n, hn, Or.inr ⟨0, he⟩, fun _ hz ↦ hz.inactive ha,
    fun z _ ↦ passes_block σ Y n z⟩

#print axioms enter_anchor
#print axioms core_to_tip

end Cerny166.Pressure
