/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideCounts204
public import WideMarks204

/-!
# How many m-sets can have short lists of successive new pairs?

A list of length t on a link contributes t fresh pairs after any list
on the deletion. If no link is small, the mean deletion size suffices.
No linear rank hypothesis or hypothesis on a common core is needed.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset
open scoped Classical

variable {Q : Type*} [DecidableEq Q] {A P : Finset (Finset Q)} {v : Q}
  {X : Finset Q} {q t a b s : ℕ}

/-- Columns indexed by individual points. -/
abbrev PointMarks (A : Finset (Finset Q)) (X : Finset Q) : Prop :=
  Visible (fun x T ↦ x ∈ T) A X

/-- Columns indexed by pairs. The isolating row must lie in the stated family. -/
structure PairMarks (A P : Finset (Finset Q)) : Prop where
  two : ∀ e ∈ P, e.card = 2
  vis : Visible (fun e T ↦ e ⊆ T) A P

/-- A uniform bound on all triangular certificates in the family. -/
def PairBudget (A : Finset (Finset Q)) (s : ℕ) : Prop :=
  ∀ P : Finset (Finset Q), PairMarks A P → P.card ≤ s

theorem PointMarks.sub (h : PointMarks A X) : X ⊆ ground A :=
  fun _ hx ↦ mem_ground.mpr (h.covers hx)

theorem largest_points (A : Finset (Finset Q)) :
    ∃ X, PointMarks A X ∧ ∀ Y, PointMarks A Y → Y.card ≤ X.card := by
  let choices := (ground A).powerset.filter (PointMarks A)
  have mem (Y : Finset Q) (h : PointMarks A Y) : Y ∈ choices :=
    mem_filter.mpr ⟨mem_powerset.mpr (PointMarks.sub h), h⟩
  obtain ⟨X, hx, high⟩ := exists_max_image choices card ⟨∅, mem _ (visible_empty _ _)⟩
  exact ⟨X, (mem_filter.mp hx).2, fun Y hy ↦ high Y (mem Y hy)⟩

theorem point_add (hv : v ∈ ground A) (old : PointMarks (deletion A v) X) :
    ∃ Y, PointMarks A Y ∧ Y.card = X.card + 1 := by
  obtain ⟨T, ht, hx⟩ := mem_ground.mp hv
  have new : PointMarks A {v} := visible_one ht hx
  have join := old.join new (filter_subset ..) (by
    intro x hx U hu
    rw [mem_singleton.mp hx]
    exact (mem_deletion.mp hu).2)
  exact ⟨_, join.1, by rw [join.2, card_singleton]⟩

theorem point_count (shape : Uniform A (q + 1))
    (bound : ∀ X, PointMarks A X → X.card ≤ t) : A.card ≤ pointCap q t := by
  induction A using Finset.strongInductionOn generalizing t with
  | _ A ih =>
    by_cases small : (ground A).card ≤ q + t
    · exact shape.cap.trans (Nat.choose_le_choose _ small)
    have ht : 1 ≤ t := by
      obtain ⟨x, mem⟩ := card_pos.mp (show 0 < (ground A).card by omega)
      obtain ⟨T, ho, hx⟩ := mem_ground.mp mem
      have h : PointMarks A {x} := visible_one ho hx
      simpa using bound _ h
    apply shape.by_average (by omega) (pointCap_mean q ht (by omega))
    intro v hv
    apply ih _ (deletion_smaller hv) (shape.del v)
    intro X marks
    obtain ⟨Y, vis, eq⟩ := point_add hv marks
    have := bound Y vis
    omega

theorem pair_add (old : PairMarks (deletion A v) P) (extra : PointMarks (link A v) X) :
    ∃ R, PairMarks A R ∧ R.card = P.card + X.card := by
  let g := fun x : Q ↦ ({v, x} : Finset Q)
  have ne (x : Q) (hx : x ∈ X) : x ≠ v := by
    obtain ⟨T, ht, hm⟩ := extra.covers hx
    intro eq
    exact (mem_link.mp ht).1 (eq ▸ hm)
  have inj : Set.InjOn g ↑X := by
    intro x hx y _ eq
    have mem : x ∈ g y := by rw [← eq]; simp [g]
    exact mem_singleton.mp ((mem_insert.mp mem).resolve_left (ne x hx))
  have add : Visible (fun e T ↦ e ⊆ T) A (X.image g) := by
    apply extra.lift (insert v) g (fun _ ht ↦ (mem_link.mp ht).2)
    intro x hx T _
    have nz := ne x hx
    simp [g, insert_subset_iff, nz]
  have sub : deletion A v ⊆ A := filter_subset ..
  obtain ⟨joined, eq⟩ := old.vis.join add sub (by
    intro y hy T ht iy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (mem_deletion.mp ht).2 (iy (mem_insert_self ..)))
  refine ⟨_, ⟨?_, joined⟩, by rw [eq, card_image_of_injOn inj]⟩
  intro e he
  rcases mem_union.mp he with hp | hg
  · exact old.two e hp
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    exact card_pair (ne x hx).symm

theorem PairBudget.split (h : PairBudget A s) (old : PairMarks (deletion A v) P)
    (extra : PointMarks (link A v) X) : P.card + X.card ≤ s := by
  obtain ⟨R, marks, len⟩ := pair_add old extra
  exact len.symm.trans_le (h _ marks)

omit [DecidableEq Q] in
theorem PairBudget.positive (h : PairBudget A s) (shape : Uniform A (q + 2))
    (ne : A.Nonempty) : 0 < s := by
  obtain ⟨T, ht⟩ := ne
  obtain ⟨e, sub, card⟩ := exists_subset_card_eq (show 2 ≤ T.card by rw [shape _ ht]; omega)
  have one : PairMarks A {e} :=
    ⟨fun f hf ↦ by rw [mem_singleton.mp hf]; exact card, visible_one ht sub⟩
  have bound := h _ one
  rw [card_singleton] at bound
  exact bound

/-- The exact pair case of the uniform family inequality. No finiteness
assumption on Q is needed because the family itself is finite. -/
theorem pair_count (shape : Uniform A (q + 2)) (residue : b < a)
    (bound : PairBudget A (a.choose 2 + b)) : A.card ≤ pairCap q a b := by
  induction A using Finset.strongInductionOn generalizing a b with
  | _ A ih =>
    by_cases small : (ground A).card ≤ q + a
    · exact (shape.cap.trans (Nat.choose_le_choose _ small)).trans (Nat.le_add_right ..)
    have ha : 2 ≤ a := by
      obtain ⟨v, mem⟩ := card_pos.mp (show 0 < (ground A).card by omega)
      obtain ⟨T, ht, _⟩ := mem_ground.mp mem
      have pos := bound.positive shape ⟨T, ht⟩
      by_contra! bad
      rw [Nat.choose_eq_zero_of_lt bad] at pos
      omega
    by_cases scarce : ∃ v ∈ ground A, ∀ X, PointMarks (link A v) X → X.card < a
    · obtain ⟨v, hv, low⟩ := scarce
      obtain ⟨X, hx, best⟩ := largest_points (link A v)
      have size := point_count (shape.through v) best
      obtain ⟨x, y, hxy, eq, sum⟩ := pairCap_split q ha residue (low X hx)
      have bill : PairBudget (deletion A v) (x.choose 2 + y) := by
        intro P marks
        have := bound.split marks hx
        omega
      have smaller := ih _ (deletion_smaller hv) (shape.del v) hxy bill
      rw [← deletion_link A v]
      exact (Nat.add_le_add smaller size).trans sum
    · apply shape.by_average (by omega) (pairCap_mean q ha residue (by omega))
      intro v hv
      have exists_big : ∃ X, PointMarks (link A v) X ∧ a ≤ X.card := by
        by_contra! bad
        exact scarce ⟨v, hv, bad⟩
      obtain ⟨X, hx, large⟩ := exists_big
      apply ih _ (deletion_smaller hv) (shape.del v) (by omega)
      intro P marks
      exact pair_delete ha large (bound.split marks hx)

#print axioms point_count
#print axioms pair_count

end Cerny204.Wide
