/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Connect166

/-!
# A reset word below the conjectured bound for the two-ring family
-/

@[expose] public section

namespace Cerny166.Pressure

open Cerny104 Finset

variable {m L : ℕ} [NeZero m] [NeZero L] {Y : Finset (Fin m)}

/-- Clear each original anchor while keeping all earlier arrivals in the core. -/
theorem drain_set (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (S : Finset (Fin m)) :
    ∃ w : List Bool, w.length ≤ S.card * (20 * m) ∧
      (∀ i ∈ S, Core (run (act σ Y L) w (Oa L i))) ∧
      (∀ z, Core z → Core (run (act σ Y L) w z)) ∧
      (∀ z, Passed z → Passed (run (act σ Y L) w z)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, by simp, fun _ h ↦ h, fun _ h ↦ h⟩
  | insert i S hi ih =>
    obtain ⟨u, hu, hs, hc, hp⟩ := ih
    obtain ⟨v, hv, hi', hc', hp'⟩ := drain_one σ hy (hp (Oa L i) (Or.inr ⟨i, rfl⟩))
    refine ⟨u ++ v, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hi, Nat.succ_mul]
      exact Nat.add_le_add hu hv
    · intro j hj
      rw [run_cat, Function.comp_apply]
      rcases mem_insert.mp hj with rfl | hj
      · exact hi'
      · exact hc' _ (hs j hj)
    · intro z hz
      rw [run_cat, Function.comp_apply]
      exact hc' _ (hc z hz)
    · intro z hz
      rw [run_cat, Function.comp_apply]
      exact hp' _ (hp z hz)

/-- Keep one reference state throughout the successive pair mergers. -/
theorem merge_set (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) (S : Finset (Fin L)) :
    ∃ w : List Bool, w.length ≤ S.card * (L + 38 * m) ∧
      (∀ i ∈ S, run (act σ Y L) w (q m i) = run (act σ Y L) w (G L 0)) ∧
      (∀ z, Core z → Core (run (act σ Y L) w z)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, by simp, fun _ h ↦ h⟩
  | insert i S hi ih =>
    obtain ⟨u, hu, hs, hc⟩ := ih
    have hq := hc (q m i) (Or.inr ⟨i, rfl⟩)
    have hG := hc (G L 0) (Or.inl rfl)
    obtain ⟨v, hv, he, hm⟩ := core_pair σ hy hq hG
    refine ⟨u ++ v, ?_, ?_, ?_⟩
    · rw [List.length_append, card_insert_of_notMem hi, Nat.succ_mul]
      exact Nat.add_le_add hu hv
    · intro j hj
      rw [run_cat, Function.comp_apply, Function.comp_apply]
      rcases mem_insert.mp hj with rfl | hj
      · exact he
      · rw [hs j hj]
    · intro z hz
      rw [run_cat, Function.comp_apply]
      exact hm _ (hc z hz)

theorem reset_short (L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) :
    ∃ w : List Bool, w.length ≤ 1 + m * (20 * m) + L * (L + 38 * m) ∧
      ∃ z, ∀ x, run (act σ Y L) w x = z := by
  obtain ⟨u, hu, hs, hc, -⟩ := drain_set (L := L) σ hy univ
  obtain ⟨v, hv, he, -⟩ := merge_set σ hy (univ : Finset (Fin L))
  rw [card_univ, Fintype.card_fin] at hu hv
  refine ⟨false :: (u ++ v), by rw [List.length_cons, List.length_append]; omega,
    run (act σ Y L) v (G L 0), ?_⟩
  intro x
  have hx : Core (run (act σ Y L) u (act σ Y L false x)) := by
    rcases passes σ Y x with hz | ⟨i, hz⟩
    · exact hc _ hz
    · rw [hz]
      exact hs i (mem_univ _)
  rw [run_cons, run_cat, Function.comp_apply]
  rcases hx with h | ⟨i, h⟩
  · rw [h]
  · rw [h, he i (mem_univ _)]

theorem reset_cerny (L : ℕ) [NeZero L] (σ : Equiv.Perm (Fin m)) (hy : 1 < Y.card) :
    ∃ w : List Bool, w.length ≤ (Fintype.card (State m L) - 1) ^ 2 ∧
      ∃ z, ∀ x, run (act σ Y L) w x = z := by
  obtain ⟨w, hw, he⟩ := reset_short L σ hy
  refine ⟨w, hw.trans ?_, he⟩
  rw [state_card]
  have hm := NeZero.pos m
  have hp := NeZero.pos L
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 40 * m + L by omega)
  rw [hd, Nat.add_sub_cancel_left]
  have hL := Nat.mul_le_mul_right L hm
  have hM := Nat.mul_le_mul_right m hm
  have hs : d + 1 = 40 * m + L := by omega
  have hsq := congrArg (fun i : ℕ ↦ i ^ 2) hs
  nlinarith

#print axioms reset_short
#print axioms reset_cerny

end Cerny166.Pressure
