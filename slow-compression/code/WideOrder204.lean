/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideSharp204

/-!
# The list formulation and its sharp extremal value

Here an entry consists of a mark and a row. Pairwise compares all earlier
and later entries, not only adjacent entries.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq β] {C : Finset α} {R : β → α → Prop}
  {X : Finset β} {l : List (β × α)}

/-- Each entry has a valid mark, absent from every earlier row in the list. -/
structure MarkList (R : β → α → Prop) (C : Finset α) (l : List (β × α)) : Prop where
  rows : ∀ z ∈ l, z.2 ∈ C ∧ R z.1 z.2
  fresh : l.Pairwise (fun i j ↦ ¬R j.1 i.2)

theorem Visible.order (h : Visible R C X) :
    ∃ l : List (β × α), MarkList R C l ∧ (l.map Prod.fst).toFinset = X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    · obtain ⟨x, hx, T, ht, rel, only⟩ := h X (Subset.refl _) ne
      have smaller : Visible R C (X.erase x) :=
        fun _ sub nz ↦ h _ (sub.trans (erase_subset ..)) nz
      obtain ⟨l, list, eq⟩ := ih _ (erase_ssubset hx) smaller
      refine ⟨(x,T) :: l, ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | tail
        · exact ⟨ht, rel⟩
        exact list.rows _ tail
      · refine List.pairwise_cons.mpr ⟨?_, list.fresh⟩
        intro z hz use
        have inRest : z.1 ∈ X.erase x := by
          rw [← eq]
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)
        obtain ⟨other, old⟩ := mem_erase.mp inRest
        exact other (only z.1 old use)
      · rw [List.map_cons, List.toFinset_cons, eq]
        exact insert_erase hx
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨[], ⟨by simp, by simp⟩, by simp⟩

theorem MarkList.columns (h : MarkList R C l) :
    Visible R C (l.map Prod.fst).toFinset ∧ (l.map Prod.fst).toFinset.card = l.length := by
  induction l with
  | nil => exact ⟨visible_empty _ _, rfl⟩
  | cons z l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp h.fresh
    obtain ⟨mem, rel⟩ := h.rows z (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨vis, num⟩ := ih ⟨fun _ hz ↦ h.rows _ (List.mem_cons.mpr (Or.inr hz)), rest⟩
    have misses (y : β) (hy : y ∈ (l.map Prod.fst).toFinset) : ¬R y z.2 := by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact first w hw
    have out : z.1 ∉ (l.map Prod.fst).toFinset := fun h' ↦ misses _ h' rel
    rw [List.map_cons, List.toFinset_cons, card_insert_of_notMem out, num, List.length_cons]
    refine ⟨?_, rfl⟩
    intro Y sub nz
    by_cases hit : z.1 ∈ Y
    · refine ⟨z.1, hit, z.2, mem, rel, ?_⟩
      intro y hy hrel
      exact (mem_insert.mp (sub hy)).resolve_right fun hy' ↦ misses _ hy' hrel
    · apply vis Y _ nz
      intro y hy
      exact (mem_insert.mp (sub hy)).resolve_left fun eq ↦ hit (eq ▸ hy)

variable {Q : Type*} [DecidableEq Q] {A : Finset (Finset Q)}
  {q a b s : ℕ}

/-- The literal pair sequence of the extremal problem. -/
def FreshPairs (A : Finset (Finset Q)) (l : List (Finset Q × Finset Q)) : Prop :=
  MarkList (fun e T ↦ e ⊆ T) A l ∧ ∀ z ∈ l, z.1.card = 2

theorem PairMarks.toList {P : Finset (Finset Q)} (h : PairMarks A P) :
    ∃ l, FreshPairs A l ∧ l.length = P.card := by
  obtain ⟨l, chain, eq⟩ := h.vis.order
  refine ⟨l, ⟨chain, ?_⟩, chain.columns.2.symm.trans (congrArg card eq)⟩
  intro z hz
  apply h.two
  rw [← eq]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)

theorem pair_budget_iff :
    PairBudget A s ↔ ∀ l, FreshPairs A l → l.length ≤ s := by
  constructor
  · intro bound l h
    obtain ⟨vis, num⟩ := h.1.columns
    rw [← num]
    apply bound
    refine ⟨?_, vis⟩
    intro e he
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact h.2 _ hz
  · intro all P hp
    obtain ⟨l, marks, len⟩ := hp.toList
    exact len.symm.trans_le (all _ marks)

theorem fresh_pair_bound (shape : Uniform A (q + 2)) (residue : b < a)
    (short : ∀ l, FreshPairs A l → l.length ≤ a.choose 2 + b) :
    A.card ≤ (q + a).choose (q + 2) + (q + b).choose (q + 1) :=
  pair_count shape residue (pair_budget_iff.mpr short)

/-- The exact maximum for every feasible length and finite ambient type. -/
theorem fresh_pair_sharp (Q : Type*) [DecidableEq Q] [Fintype Q]
    (enough : q + 2 ≤ Fintype.card Q) (residue : b < a)
    (feasible : a.choose 2 + b ≤ (Fintype.card Q - q).choose 2) :
    ∃ A : Finset (Finset Q), Uniform A (q + 2) ∧
      (∀ l, FreshPairs A l → l.length ≤ a.choose 2 + b) ∧
      (∃ l, FreshPairs A l ∧ l.length = a.choose 2 + b) ∧
      A.card = (q + a).choose (q + 2) + (q + b).choose (q + 1) := by
  have fit : q + a ≤ Fintype.card Q := by
    by_contra! bad
    have ord := Nat.choose_le_choose 2 (show Fintype.card Q - q + 1 ≤ a by omega)
    rw [choose_pair_succ] at ord
    omega
  have extra : b = 0 ∨ q + a < Fintype.card Q := by
    by_cases same : q + a = Fintype.card Q
    · rw [show Fintype.card Q - q = a by omega] at feasible
      exact Or.inl (by omega)
    exact Or.inr (by omega)
  obtain ⟨A, P, shape, marks, budget, size, count⟩ := pair_sharp Q residue fit extra
  obtain ⟨l, fresh, len⟩ := marks.toList
  exact ⟨A, shape, pair_budget_iff.mp budget, ⟨l, fresh, len.trans size⟩, count⟩

#print axioms fresh_pair_bound
#print axioms fresh_pair_sharp

end Cerny204.Wide
