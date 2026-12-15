/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EightDifference103

/-!
# A binary circular counterexample to Conjecture 5.2 of Venturi, arXiv:2511.16611v2
-/

@[expose] public section

noncomputable section

namespace Cerny103

namespace Eight

open Finset

theorem all_differences {W} (hW : Invariant W)
    (d : point 0 - point 1 ∈ W) (k : Q) : point k - point 0 ∈ W := by
  have step (i : Q) : point (i+1) - point i ∈ W := by
    have h := W.neg_mem (rotate_mem hW d i)
    simpa only [rotate_sub, rotate_point, zero_add, neg_sub, add_comm 1 i] using h
  induction k using Fin.induction with
  | zero => simpa only [sub_self] using W.zero_mem
  | succ j ih =>
      rw [show (j.succ : Q) = j.castSucc + 1 from (by clear ih; revert j; decide)]
      simpa only [sub_add_sub_cancel] using W.add_mem (step j.castSucc) ih

theorem point_sum (v : Row) : ∑ i : Q, v i • point i = v := by
  funext j
  simp [Finset.sum_apply, point]

theorem span_aug {W} (hW : Invariant W) (d : point 0 - point 1 ∈ W) : aug ≤ W := by
  intro v hv
  have h := W.sum_mem (t := univ) fun i _ ↦ W.smul_mem (v i) (all_differences hW d i)
  change ∑ i, v i = 0 at hv
  simpa only [smul_sub, sum_sub_distrib, point_sum, ← sum_smul, hv, zero_smul, sub_zero] using h

/-- The only complex invariant subspaces inside the augmentation are zero and itself. -/
theorem irreducible (W : Submodule ℂ Row) (hW : Invariant W) : W = ⊥ ∨ W = aug := by
  by_cases z : ∀ v ∈ W, v = 0
  · exact Or.inl (eq_bot_iff.mpr fun v hv ↦ by rw [z v hv]; exact Submodule.zero_mem _)
  push Not at z
  obtain ⟨v, hv, ne⟩ := z
  exact Or.inr (le_antisymm hW.1 (span_aug hW (difference hW hv ne)))

theorem cycle_word (k : ℕ) (x : Q) :
    run (List.replicate k false) x = x + Fin.ofNat 8 k := by
  induction k generalizing x with
  | zero => simp [run, Fin.ofNat]
  | succ k ih =>
      rw [List.replicate_succ]
      change run (List.replicate k false) (x+1) = _
      rw [ih]
      have ksucc : Fin.ofNat 8 k.succ = Fin.ofNat 8 k + 1 := by
        apply Fin.ext
        change (k+1)%8 = (k%8+1)%8
        exact Nat.add_mod k 1 8
      rw [ksucc, add_assoc, add_comm 1]

theorem circular (x y : Q) : ∃ k, run (List.replicate k false) x = y := by
  refine ⟨(y-x).val, ?_⟩
  rw [cycle_word, show Fin.ofNat 8 (y-x).val = y-x from Fin.ext (Nat.mod_eq_of_lt (y-x).isLt)]
  exact add_sub_cancel _ _

/-- All assertions refer to the same transition table. The two letters are the
full cycle and the table [0,0,1,0,3,3,1,3]. -/
theorem venturi_counterexample :
    (∀ x y : Q, ∃ k, run (List.replicate k false) x = y) ∧
    rank [true, true] = 1 ∧ rank [true] = 3 ∧ rank [false] = 8 ∧
    (∀ W : Submodule ℂ Row, Invariant W → W = ⊥ ∨ W = aug) ∧
    ∀ w : List Bool, rank w ≠ 2 :=
  ⟨circular, reset, ranks_of_generators.1, ranks_of_generators.2, irreducible, no_rank_two⟩

#print axioms irreducible
#print axioms venturi_counterexample

end Eight

end Cerny103
