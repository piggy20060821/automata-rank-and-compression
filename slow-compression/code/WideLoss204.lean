/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideRows204

/-!
# Order statistics of the first loss in a complete deterministic action

Each family of m-sets obeys the distribution bound provided at least one
member can lose a state. The paid version permits a different genuine
prefix for each covered pair, including cliques that are not full images.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset Cerny203.Wide
open scoped Classical

variable {Q L : Type*} [DecidableEq Q] {F : L → Q → Q} {A : Finset (Finset Q)}
  {m k a b M T : ℕ} {I : Finset Q}

/-- One real word minimizing the first loss over the whole starting family. -/
theorem SomeLoss.earliest (active : SomeLoss F A) :
    ∃ S ∈ A, ∃ w : List L, Short F S w ∧ Slow F A w.length := by
  have p : ∃ t : ℕ, ∃ S ∈ A, ∃ w : List L, w.length = t ∧ (move F S w).card < S.card := by
    obtain ⟨S, hs, w, loss⟩ := active
    exact ⟨w.length, S, hs, w, rfl, loss⟩
  obtain ⟨S, hs, w, len, loss⟩ := Nat.find_spec p
  have slow : Slow F A w.length := by
    intro U hu v hv
    rw [len]
    exact Nat.find_min' p ⟨U, hu, v, rfl, hv⟩
  exact ⟨S, hs, w, ⟨loss, slow _ hs⟩, slow⟩

/-- The general distribution inequality, retaining any valid capacity on
reachable supports. One compressible member is enough. -/
theorem distribution (size : 2 ≤ m) (shape : Uniform A m) (active : SomeLoss F A)
    (slow : Slow F A k) (available : Capacity (From F A) m M)
    (residue : b < a) (limit : M ≤ a.choose 2 + b + (k - 1)) :
    A.card ≤ pairCap (m - 2) a b := by
  apply pair_count (by rw [Nat.sub_add_cancel size]; exact shape) residue
  intro P marks
  have := loss_capacity shape active slow marks available
  omega

/-- If the family exceeds a threshold, a short first-loss word is available. -/
theorem small_loss (size : 2 ≤ m) (shape : Uniform A m) (active : SomeLoss F A)
    (available : Capacity (From F A) m M)
    (residue : b < a) (large : pairCap (m - 2) a b < A.card) :
    ∃ S ∈ A, ∃ w : List L, Short F S w ∧ w.length + (a.choose 2 + b) ≤ M := by
  obtain ⟨S, hs, w, first, slow⟩ := active.earliest
  refine ⟨S, hs, w, first, ?_⟩
  by_contra! bad
  have := first.pos
  exact large.not_ge (distribution size shape active slow available residue (by omega))

/-- Each pair of a hypothetical set occurs in some genuine image costing
at most T and having size at most m. Different pairs may use different words. -/
def Covered (F : L → Q → Q) (I : Finset Q) (A : Finset (Finset Q)) (m T : ℕ) : Prop :=
  ∀ S ∈ A, ∀ e : Finset Q, e.card = 2 → e ⊆ S →
    ∃ u : List L, u.length ≤ T ∧ (move F I u).card ≤ m ∧ e ⊆ move F I u

/-- Every genuine family of paid starts satisfies the coverage condition. -/
theorem covered_starts (shape : Uniform A m)
    (paid : ∀ S ∈ A, ∃ u : List L, u.length ≤ T ∧ move F I u = S) :
    Covered F I A m T := by
  intro S hs e _ sub
  obtain ⟨u, len, eq⟩ := paid S hs
  exact ⟨u, len, by rw [eq, shape _ hs], by rw [eq]; exact sub⟩

/-- Recover a real prefix from the pair used by the chosen loss word. -/
theorem covered_word (size : 2 ≤ m) (shape : Uniform A m) (active : SomeLoss F A)
    (available : Capacity (From F A) m M) (paid : Covered F I A m T)
    (residue : b < a) (large : pairCap (m - 2) a b < A.card) :
    ∃ w : List L, w.length + (a.choose 2 + b) ≤ T + M ∧ (move F I w).card < m := by
  obtain ⟨S, hs, v, first, bill⟩ := small_loss size shape active available residue large
  obtain ⟨e, two, sub, path⟩ := first.mark
  obtain ⟨u, len, atMost, incl⟩ := paid S hs e two sub
  have drop := loss_of_subset incl path.loss
  exact ⟨u ++ v, by rw [List.length_append]; omega, by rw [move_append]; omega⟩

/-- Any one word of image size below m ensures the needed existence assumption. -/
theorem loss_from_word (shape : Uniform A m) (ne : A.Nonempty)
    (sub : ∀ S ∈ A, S ⊆ I) (low : ∃ w : List L, (move F I w).card < m) :
    SomeLoss F A := by
  obtain ⟨S, hs⟩ := ne
  obtain ⟨w, drop⟩ := low
  have le : (move F S w).card ≤ (move F I w).card := card_le_card (image_mono _ (sub _ hs))
  exact ⟨S, hs, w, by rw [shape _ hs]; omega⟩

variable [Fintype Q]

/-- The ordinary Frankl capacity in m states selected out of the whole universe. -/
abbrev room (Q : Type*) [Fintype Q] (m : ℕ) :=
  (Fintype.card Q - m + 2).choose 2

/-- The family of m-sets of finite first-loss time at least k, for positive k.
Uncompressible rows have cost zero by convention in Triangle203. -/
noncomputable def late (F : L → Q → Q) (m k : ℕ) :=
  ((univ : Finset Q).powersetCard m).filter fun S ↦ k ≤ cost F S

@[simp] theorem mem_late {S : Finset Q} :
    S ∈ late F m k ↔ S.card = m ∧ k ≤ cost F S := by
  simp [late, mem_powersetCard]

/-- Count all finite first-loss times in the indicated upper tail. No
synchronization, transitivity or restriction on the alphabet is assumed. -/
theorem late_count (F : L → Q → Q) (size : 2 ≤ m) (residue : b < a)
    (positive : 0 < k) (limit : room Q m ≤ a.choose 2 + b + (k - 1)) :
    (late F m k).card ≤ pairCap (m - 2) a b := by
  by_cases active : (late F m k).Nonempty
  · have can : SomeLoss F (late F m k) := by
      obtain ⟨S, hs⟩ := active
      refine ⟨S, hs, ?_⟩
      have high := (mem_late.mp hs).2
      by_contra none
      have no : ¬∃ j : ℕ, ∃ w : List L, w.length = j ∧ (move F S w).card < S.card := by
        rintro ⟨_, w, _, h⟩
        exact none ⟨w, h⟩
      rw [cost, dite_eq_right no] at high
      omega
    have safe : Slow F (late F m k) k := by
      intro S hs w loss
      obtain ⟨v, first, len⟩ := short_exists ⟨w, loss⟩
      exact ((mem_late.mp hs).2.trans_eq len.symm).trans (first.least w loss)
    exact distribution size (fun _ h ↦ (mem_late.mp h).1) can safe
      (full_capacity _ _) residue limit
  · rw [not_nonempty_iff_eq_empty.mp active, card_empty]
    exact Nat.zero_le _

/-- The binomial threshold and the first-loss family size in one statement. -/
theorem tail_bound (F : L → Q → Q) (size : 2 ≤ m) (residue : b < a) :
    (late F m (room Q m - (a.choose 2 + b) + 1)).card ≤
      (m - 2 + a).choose m + (m - 2 + b).choose (m - 1) := by
  have cap := late_count F size residue
    (k := room Q m - (a.choose 2 + b) + 1) (by omega) (by omega)
  unfold pairCap pointCap at cap
  rwa [Nat.sub_add_cancel size, show m - 2 + 1 = m - 1 by omega] at cap

/-- A physical rank drop from the full state set with a paid pair cover. -/
theorem paid_word (size : 2 ≤ m) (shape : Uniform A m)
    (low : ∃ w : List L, (move F univ w).card < m) (paid : Covered F univ A m T)
    (residue : b < a) (large : pairCap (m - 2) a b < A.card) :
    ∃ w : List L, w.length + (a.choose 2 + b) ≤ T + room Q m ∧
      (move F univ w).card < m := by
  have ne := card_pos.mp (show 0 < A.card by omega)
  have active := loss_from_word shape ne (fun _ _ ↦ subset_univ _) low
  exact covered_word size shape active (full_capacity _ _) paid residue large

#print axioms distribution
#print axioms small_loss
#print axioms covered_word
#print axioms tail_bound
#print axioms paid_word

end Cerny204.Wide
