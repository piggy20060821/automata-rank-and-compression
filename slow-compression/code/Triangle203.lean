/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cuts203
public import Splice203
public import Sample203

/-!
# One local completion test for all prescribed triples

Only merging of all pairs is assumed. The longest pair path is selected before
the tested position, before the completion budget and before the initial triple.
-/

@[expose] public section

namespace Cerny203.Wide

open Finset
open scoped Classical

variable {Q A : Type*} [DecidableEq Q] {F : A → Q → Q} {S : Finset Q} {v : List A}

/-- Actual minimum length of a loss, set to zero if a loss is impossible. -/
noncomputable def cost (F : A → Q → Q) (S : Finset Q) : ℕ :=
  if p : ∃ j : ℕ, ∃ w : List A, w.length = j ∧ (move F S w).card < S.card
  then Nat.find p else 0

theorem short_exists (loss : ∃ w : List A, (move F S w).card < S.card) :
    ∃ v : List A, Short F S v ∧ v.length = cost F S := by
  obtain ⟨w, hw⟩ := loss
  have p : ∃ j : ℕ, ∃ w : List A, w.length = j ∧ (move F S w).card < S.card :=
    ⟨w.length, w, rfl, hw⟩
  obtain ⟨u, len, drop⟩ := Nat.find_spec p
  refine ⟨u, ⟨drop, ?_⟩, by rw [cost, dite_eq_left p]; exact len⟩
  intro z hz
  rw [len]
  exact Nat.find_min' p ⟨z, rfl, hz⟩

theorem Short.price (a : Short F S v) : cost F S = v.length := by
  obtain ⟨w, sh, len⟩ := short_exists ⟨v, a.loss⟩
  exact len.symm.trans (sh.equal a)

/-- Pairwise compression is all that is needed. -/
def PairwiseMerge (F : A → Q → Q) : Prop :=
  ∀ e : Finset Q, e.card = 2 → ∃ w : List A, (move F e w).card < e.card

theorem pair_in (size : 2 ≤ S.card) : ∃ e : Finset Q, e.card = 2 ∧ e ⊆ S := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y, hy, diff⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset Q).card < S.card by rw [card_singleton]; omega)
  exact ⟨{y, x}, card_pair (by simpa using diff), pair_inside hy hx⟩

theorem PairwiseMerge.first (sync : PairwiseMerge F) (size : 2 ≤ S.card) :
    ∃ v : List A, Short F S v ∧ v.length = cost F S := by
  obtain ⟨e, two, sub⟩ := pair_in size
  obtain ⟨w, loss⟩ := sync e two
  exact short_exists ⟨w, loss_of_subset sub loss⟩

variable [Fintype Q]

theorem true_prices (F : A → Q → Q) : Prices F (pairs Q) (cost F) :=
  ⟨fun e two _ sh ↦ ⟨(mem_pairs e).mpr two, sh.price⟩⟩

theorem pair_length (two : S.card = 2) (a : Short F S v) : v.length ≤ (pairs Q).card := by
  let P := slot F S v
  have marks : ∀ i ∈ Icc 1 v.length, P i ∈ pairs Q ∧ cost F (P i) = i := by
    intro i hi
    exact (true_prices F).slot_price two a (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have inj : Set.InjOn P ↑(Icc 1 v.length) := by
    intro i hi j hj eq
    exact (marks i hi).2.symm.trans ((congrArg (cost F) eq).trans (marks j hj).2)
  have incl : (Icc 1 v.length).image P ⊆ pairs Q := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact (marks i hi).1
  have len := card_le_card incl
  rw [card_image_of_injOn inj, Nat.card_Icc] at len
  omega

/-- Elementary three-state first compression in the physical action. -/
theorem triple_length (three : S.card = 3) (first : Short F S v) :
    v.length ≤ (Fintype.card Q - 1).choose 2 := by
  obtain ⟨e, two, sub, a⟩ := first.mark
  have cap : v.length + Fintype.card Q ≤ (pairs Q).card + 1 := by
    apply fresh_triple_count v.length (slot F e v) (slot F S v)
    · exact fun _ hi ↦ (slot_size a (mem_Icc.mp hi).1).trans two
    · exact fun _ hi ↦ (slot_size first (mem_Icc.mp hi).1).trans three
    · exact fun _ _ ↦ image_mono _ sub
    · intro i hi j hj incl
      obtain ⟨pi, li⟩ := mem_Icc.mp hi
      obtain ⟨pj, lj⟩ := mem_Icc.mp hj
      have loss := loss_of_subset incl (a.suffix pj).loss
      have bound := (first.suffix pi).least _ loss
      rw [List.length_drop, List.length_drop] at bound
      omega
  have eq := Nat.choose_succ_succ (Fintype.card Q - 1) 1
  have low := card_le_univ S
  rw [show (Fintype.card Q - 1).succ = Fintype.card Q by omega,
    Nat.choose_one_right] at eq
  rw [size_pairs] at cap
  change (Fintype.card Q).choose 2 =
    Fintype.card Q - 1 + (Fintype.card Q - 1).choose 2 at eq
  omega

theorem PairwiseMerge.longest (sync : PairwiseMerge F) (size : 2 ≤ Fintype.card Q) :
    ∃ (P : Finset Q) (w : List A), P.card = 2 ∧ Short F P w ∧
      ∀ e ∈ pairs Q, cost F e ≤ w.length := by
  obtain ⟨e, two, _⟩ := pair_in (show 2 ≤ (univ : Finset Q).card by simpa using size)
  obtain ⟨P, mem, top⟩ := exists_max_image (pairs Q) (cost F) ⟨e, (mem_pairs e).mpr two⟩
  have pc := (mem_pairs _).mp mem
  obtain ⟨w, sh, len⟩ := sync.first pc.ge
  exact ⟨P, w, pc, sh, fun x hx ↦ (top x hx).trans_eq len.symm⟩

theorem PairwiseMerge.after (sync : PairwiseMerge F) {D : ℕ}
    (top : ∀ e ∈ pairs Q, cost F e ≤ D) (le : S.card ≤ 2) :
    ∃ w : List A, w.length ≤ D ∧ (move F S w).card ≤ 1 := by
  by_cases two : S.card = 2
  · obtain ⟨w, sh, len⟩ := sync.first two.ge
    exact ⟨w, len.trans_le (top _ ((mem_pairs _).mpr two)), by have := sh.loss; omega⟩
  · exact ⟨[], Nat.zero_le _, by rw [move_nil]; omega⟩

/-- Equation (1) with no prescribed alphabet size and no unproved diameter hypotheses.
The tests concern only triples of price k containing a single preselected pair. -/
theorem one_pair_test (sync : PairwiseMerge F) (size : 3 ≤ Fintype.card Q) :
    ∃ (P : Finset Q) (w : List A), P.card = 2 ∧ Short F P w ∧
      (∀ e ∈ pairs Q, cost F e ≤ w.length) ∧
      ∀ k q : ℕ, 0 < k → k ≤ w.length →
      (∀ T : Finset Q, T.card = 3 → slot F P w k ⊆ T → cost F T = k →
        ∃ z : List A, z.length ≤ k + q ∧ (move F T z).card ≤ 1) →
      ∀ S : Finset Q, S.card = 3 →
        ∃ z : List A, z.length ≤ max ((Fintype.card Q).choose 2 + k - 1)
          ((Fintype.card Q - 1).choose 2 + q) ∧ (move F S z).card ≤ 1 := by
  obtain ⟨P, w, two, path, top⟩ := sync.longest (by omega)
  refine ⟨P, w, two, path, top, ?_⟩
  intro k q pos le test S three
  obtain ⟨v, first, _⟩ := sync.first (show 2 ≤ S.card by omega)
  have cap := pair_length two path
  have bill := (true_prices F).bill first two path pos top (fun T ↦ T.card ≤ 1)
    _ w.length q (triple_length three first) (sync.after top (by have := first.loss; omega))
  rw [Nat.add_sub_of_le cap, size_pairs] at bill
  apply bill
  intro u _ card sub short
  apply test _ (card.trans three) sub
  rw [short.price, List.length_drop]
  omega

#print axioms triple_length
#print axioms one_pair_test

end Cerny203.Wide
