/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Core166

/-!
# Strong connectivity and a linear merger for every pair
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104

variable {m L : ℕ} [NeZero m] [NeZero L]
    {σ : Equiv.Perm (Fin m)} {Y : Finset (Fin m)} {x y : State m L}

theorem active_G (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) :
    run (act σ Y L) (block (18 * m)) (G L 0) = Oa L 0 := by
  have hm := NeZero.pos m
  have ht : 18 * m % (20 * m) = 18 * m := Nat.mod_eq_of_lt (by omega)
  rw [block_G]
  simp only [ht, ite_true]

theorem rotate_from_zero (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (i : Fin L) :
    run (act σ Y L) (gates i.val) (q m 0) = q m i := by
  suffices ∀ n (hn : n < L),
      run (act σ Y L) (gates n) (q m 0) = q m ⟨n, hn⟩ from this i.val i.isLt
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [gates_add, run_cat, Function.comp_apply, ih (by omega)]
    change next m (⟨n, by omega⟩ : Fin L) = _
    unfold next
    split
    · rfl
    next h =>
      have : ¬ n + 1 < L := h
      omega

theorem from_tip (σ : Equiv.Perm (Fin m)) (Y : Finset (Fin m)) (z : State m L) :
    ∃ w, run (act σ Y L) w (G L 0) = z := by
  rcases z with i | i | i
  · refine ⟨block 0 ++ gates i.val, ?_⟩
    have hne : 0 % (20 * m) ≠ 18 * m := by
      have hm := NeZero.pos m
      rw [Nat.zero_mod]
      omega
    simp only [run_cat, Function.comp_apply, block_G, hne, ite_false, rotate_from_zero]
    rfl
  · refine ⟨ticks i.val, ?_⟩
    rw [ticks_G, zero_add, show Fin.ofNat (20 * m) i.val = i from
      Fin.ext (Nat.mod_eq_of_lt i.isLt)]
    rfl
  · refine ⟨block (18 * m) ++ ticks i.val, ?_⟩
    rw [run_cat, Function.comp_apply, active_G, Oa, ticks_O]
    rw [show anchor (0 : Fin m) = 0 from Fin.ext rfl, zero_add,
      show Fin.ofNat (20 * m) i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
    rfl

theorem connected (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (x y : State m L) :
    ∃ w, run (act σ Y L) w x = y := by
  obtain ⟨w, -, hw, -, -⟩ := drain_one σ hy (passes σ Y x)
  obtain ⟨n, -, hn⟩ := core_to_tip σ Y hw
  obtain ⟨v, hv⟩ := from_tip σ Y y
  refine ⟨false :: (w ++ gates n ++ v), ?_⟩
  rw [run_cons, run_cat, Function.comp_apply, run_cat, Function.comp_apply, hn, hv]

/-- One active gate sends the first arrival to the fixed anchor while all other
core states still rotate. One inactive gate merges the second arrival with it. -/
theorem merge_tip (hy : 1 < Y.card) (hx : Core x) (n : ℕ)
    (ht : run (act σ Y L) (gates n) x = G L 0) :
    ∃ w : List Bool, w.length ≤ n + 38 * m ∧
      run (act σ Y L) w (G L 0) = run (act σ Y L) w x ∧
      ∀ z, Core z → Core (run (act σ Y L) w z) := by
  by_cases he : x = G L 0
  · exact ⟨[], Nat.zero_le _, he.symm, fun _ hz ↦ hz⟩
  obtain ⟨i, rfl⟩ := hx.resolve_left he
  cases n with
  | zero => exact (he ht).elim
  | succ n =>
    rw [gates, List.replicate_succ, run_cons] at ht
    change run (act σ Y L) (gates n) (next m i) = G L 0 at ht
    obtain ⟨k, hk, hne, hk0⟩ := enter_anchor (L := L) σ hy 0
    have hg : run (act σ Y L) (block k) (G L 0) = q m 0 := by
      simp only [block_G, hne, ite_false]
    refine ⟨block (18 * m) ++ gates n ++ block k, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_append, block_length (18 * m), gates_length]
      omega
    · simp only [run_cat, Function.comp_apply, active_G, block_q, rotate_outer_zero,
        ht, hk0, hg]
    · intro z hz
      rw [run_cat, Function.comp_apply, run_cat, Function.comp_apply]
      rcases hz with rfl | ⟨j, rfl⟩
      · rw [active_G, rotate_outer_zero, hk0]
        exact Or.inr ⟨_, rfl⟩
      · rw [block_q]
        exact ((core_next j).rotate n).inactive hne

theorem merge_ordered (hy : 1 < Y.card) (hcy : Core y) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ L) (hx : run (act σ Y L) (gates i) x = G L 0)
    (hy' : run (act σ Y L) (gates j) y = G L 0) :
    ∃ w : List Bool, w.length ≤ L + 38 * m ∧
      run (act σ Y L) w x = run (act σ Y L) w y ∧
      ∀ z, Core z → Core (run (act σ Y L) w z) := by
  have hnext : run (act σ Y L) (gates (j - i)) (run (act σ Y L) (gates i) y) = G L 0 := by
    rw [← Function.comp_apply (f := run (act σ Y L) (gates (j - i))), ← run_cat,
      ← gates_add, Nat.add_sub_of_le hij]
    exact hy'
  obtain ⟨w, hw, hmerge, hstay⟩ := merge_tip hy (hcy.rotate i) (j - i) hnext
  refine ⟨gates i ++ w, ?_, ?_, ?_⟩
  · rw [List.length_append, gates_length]
    omega
  · rw [run_cat, Function.comp_apply, Function.comp_apply, hx, hmerge]
  · intro z hz
    rw [run_cat, Function.comp_apply]
    exact hstay _ (hz.rotate i)

theorem core_pair (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (hcx : Core x)
    (hcy : Core y) :
    ∃ w : List Bool, w.length ≤ L + 38 * m ∧
      run (act σ Y L) w x = run (act σ Y L) w y ∧
      ∀ z, Core z → Core (run (act σ Y L) w z) := by
  obtain ⟨i, hi, hx⟩ := core_to_tip σ Y hcx
  obtain ⟨j, hj, hy'⟩ := core_to_tip σ Y hcy
  rcases le_total i j with h | h
  · exact merge_ordered hy hcy h hj hx hy'
  obtain ⟨w, hw, he, hs⟩ := merge_ordered hy hcx h hi hy' hx
  exact ⟨w, hw, he.symm, hs⟩

theorem linear_pair (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (x y : State m L) :
    ∃ w : List Bool, w.length ≤ L + 78 * m + 1 ∧
      run (act σ Y L) w x = run (act σ Y L) w y := by
  obtain ⟨u, hu, hx, -, hp⟩ := drain_one σ hy (passes σ Y x)
  obtain ⟨v, hv, hy', hs, -⟩ := drain_one σ hy (hp _ (passes σ Y y))
  obtain ⟨w, hw, he, -⟩ := core_pair σ hy (hs _ hx) hy'
  refine ⟨false :: (u ++ v ++ w), ?_, ?_⟩
  · simp only [List.length_cons, List.length_append]
    omega
  · simp only [run_cons, run_cat, Function.comp_apply, he]

#print axioms connected
#print axioms linear_pair

end Cerny166.Pressure
