/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Observation133

/-!
# The minimum-rank square for every one-cluster automaton
-/

@[expose] public section

noncomputable section

namespace Cerny133

open Finset Function Cerny104 Cerny105 Cerny106 Cerny132

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {σ : Q → Q} {a : A} {x y z : Q} {t u v w : List A} {S T : Finset Q}
    {r i j k K q e B n m : ℕ}

variable [Fintype A]

namespace OneCluster

variable (H : OneCluster (δ a))
include H

theorem tests (l : Entry (δ a) e) (P : Capacity δ (loopSet (δ a)) r K) :
    Tests δ (loopSet (δ a)) K (Fintype.card Q + e) := by
  intro S s b k
  have n : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨u,h,g⟩ := H.short_test l s (P.extend_long (loop_go δ a e) s n k)
  refine ⟨_,fits_tail l.out_eq u,?_,g⟩
  rw [List.length_append,List.length_replicate]
  exact Nat.add_le_add_right h e

variable [Nonempty Q]

theorem price (M : Minimum δ r) (l : Entry (δ a) e) (k : r < (loopSet (δ a)).card) :
    ∃ w : List A, (out δ w).card = r ∧
      2*w.length ≤ 2*e + 2*((loopSet (δ a)).card - 2*r)*(Fintype.card Q + e) +
        2*r*(Fintype.card Q - (loopSet (δ a)).card + e) + r*(r+1) := by
  obtain ⟨K,P⟩ := (H.hub M).capacity
  simpa only [List.length_replicate] using
    P.total (H.tests l P).repair l.out_eq (loop_go δ a e) k

/-- If the stationary image has size strictly above the true minimum, there is
an explicit saving depending on the rank, the number of off-cycle states and
the actual height of the trees. -/
theorem sharp (M : Minimum δ r) (l : Entry (δ a) e)
    (he : e ≤ Fintype.card Q - (loopSet (δ a)).card) (k : r < (loopSet (δ a)).card) :
    ∃ w : List A, (out δ w).card = r ∧
      w.length + r*(r-1)/2 +
        (Fintype.card Q - (loopSet (δ a)).card)*(Fintype.card Q - (loopSet (δ a)).card - 1)
        + (Fintype.card Q - (loopSet (δ a)).card - e)*((loopSet (δ a)).card - r + 1)
        ≤ (Fintype.card Q - r)^2 := by
  obtain ⟨K,P⟩ := (H.hub M).capacity
  have E := (H.tests l P).repair
  rw [← List.length_replicate (a := a) (n := e)] at E he
  simpa only [List.length_replicate] using P.sharp l.out_eq (loop_go δ a e) he k E

/-- The alphabet and state set are arbitrary finite types. A single letter
whose functional graph has one weak component suffices. No strong connectivity
of the automaton or synchronizing assumption is used. -/
theorem square (M : Minimum δ r) :
    ∃ w : List A, (out δ w).card = r ∧ w.length ≤ (Fintype.card Q-r)^2 := by
  have l : Entry (δ a) (Fintype.card Q - (loopSet (δ a)).card) := entered _
  apply (H.hub M).square l.out_eq (loop_go δ a _) (by simp)
  intro K P
  rw [List.length_replicate]
  exact H.tests l P

/-- For a cyclic permutation letter the saving in the non-permutation case
is at least the number of unordered pairs in a minimum image. -/
theorem circular (M : Minimum δ r) (p : Injective (δ a)) (k : r < Fintype.card Q) :
    ∃ w : List A, (out δ w).card = r ∧ w.length + r*(r-1)/2 ≤ (Fintype.card Q-r)^2 := by
  have s : loopSet (δ a) = univ :=
    eq_univ_of_forall fun x ↦ in_loop.mpr (p.mem_periodicPts x)
  have l : Entry (δ a) 0 := fun x ↦ in_loop.mpr (p.mem_periodicPts x)
  simpa only [s,card_univ,Nat.sub_self,Nat.zero_sub,Nat.zero_mul,Nat.add_zero]
    using H.sharp M l (Nat.zero_le _) (by rwa [s,card_univ])

theorem synchronizing (sync : ∃ w, ∀ x y, run δ w x = run δ w y) :
    ∃ w : List A, w.length ≤ (Fintype.card Q - 1)^2 ∧
      ∀ x y, run δ w x = run δ w y := by
  have lo (w : List A) : 1 ≤ (out δ w).card :=
    card_pos.mpr ⟨_,run_mem (mem_univ (Classical.arbitrary Q)) δ w⟩
  obtain ⟨u,h⟩ := sync
  have upper : (out δ u).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_go.mp hx
    obtain ⟨b,_,rfl⟩ := mem_go.mp hy
    exact h a b
  obtain ⟨w,e,c⟩ := H.square (r := 1) ⟨lo, u,le_antisymm upper (lo u)⟩
  exact ⟨w,c,fun x y ↦ card_le_one.mp e.le _ (run_mem (mem_univ x) δ w)
    _ (run_mem (mem_univ y) δ w)⟩

end OneCluster

#print axioms OneCluster.square
#print axioms OneCluster.sharp
#print axioms OneCluster.circular
#print axioms OneCluster.synchronizing
#print axioms OneCluster.price
#print axioms OneCluster.shorten
#print axioms Cerny132.Hub.high
#print axioms Cerny132.Capacity.sharp

end Cerny133
