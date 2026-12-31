/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideFamily204
public import Frankl114
public import Triangle203

/-!
# Triangular certificates and physical first losses

Append only the last k-1 proper levels of a shortest loss from one eligible
start. The other starts need not be compressible. All appended rows come
from actual words, so a bound restricted to reachable rows is sufficient.
-/

@[expose] public section

namespace Cerny204.Wide

open Finset Cerny203.Wide
open scoped Classical

variable {Q L : Type*} [DecidableEq Q] {A P : Finset (Finset Q)} {m k M : ℕ}
  {I : Finset ℕ} {B U : ℕ → Finset Q} {F : L → Q → Q}

/-- The import from 114 counts isolated pairs when all rows have the same size. -/
theorem PairMarks.frankl [Fintype Q] (marks : PairMarks A P) (shape : Uniform A m) :
    P.card ≤ (Fintype.card Q - m + 2).choose 2 := by
  apply Cerny114.frankl marks.two
  intro Z sub nz
  obtain ⟨e, mem, T, ht, inT, h⟩ := marks.vis Z sub nz
  exact ⟨e, mem, T, shape T ht, inT, h⟩

/-- Supports ordered by decreasing labels have an isolating row at the
largest label present in a query. The number of new marks is exactly |I|. -/
theorem ordered_marks (two : ∀ i ∈ I, (B i).card = 2)
    (sub : ∀ i ∈ I, B i ⊆ U i)
    (order : ∀ i ∈ I, ∀ j ∈ I, B j ⊆ U i → i ≤ j) :
    PairMarks (I.image U) (I.image B) ∧ (I.image B).card = I.card := by
  have inj : Set.InjOn B ↑I := by
    intro i hi j hj eq
    exact (order _ hi _ hj (eq ▸ sub _ hi)).antisymm (order _ hj _ hi (eq ▸ sub _ hj))
  refine ⟨⟨?_, ?_⟩, card_image_of_injOn inj⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact two _ hi
  · have labels : Visible (fun j i ↦ B j ⊆ U i) I I := by
      intro Z inI nz
      let i := Z.max' nz
      have hi : i ∈ I := inI (Z.max'_mem nz)
      refine ⟨i, Z.max'_mem nz, i, hi, sub i hi, ?_⟩
      intro j hj seen
      exact (le_max' Z _ hj).antisymm (order _ hi _ (inI hj) seen)
    exact labels.lift U B (fun _ hi ↦ mem_image_of_mem _ hi) (by intros; rfl)

/-- Append a disjoint collection of columns, none visible in the old rows. -/
theorem PairMarks.append {D R : Finset (Finset Q)} (old : PairMarks A P)
    (added : PairMarks D R) (fresh : ∀ e ∈ R, ∀ T ∈ A, ¬e ⊆ T) :
    PairMarks (A ∪ D) (P ∪ R) ∧ (P ∪ R).card = P.card + R.card := by
  have newVis := added.vis.extend (show D ⊆ A ∪ D from subset_union_right)
  obtain ⟨vis, eq⟩ := old.vis.join newVis subset_union_left fresh
  refine ⟨⟨?_, vis⟩, eq⟩
  intro e he
  exact (mem_union.mp he).elim (old.two e) (added.two e)

/-- At least one paid starting row has a finite first loss. -/
def SomeLoss (F : L → Q → Q) (A : Finset (Finset Q)) : Prop :=
  ∃ S ∈ A, ∃ w : List L, (move F S w).card < S.card

/-- No starting row can lose a state before k. -/
def Slow (F : L → Q → Q) (A : Finset (Finset Q)) (k : ℕ) : Prop :=
  ∀ S ∈ A, ∀ w : List L, (move F S w).card < S.card → k ≤ w.length

/-- All supports appearing in the extension are physical images of starting rows. -/
def From (F : L → Q → Q) (A : Finset (Finset Q)) (S : Finset Q) : Prop :=
  ∃ T ∈ A, ∃ w : List L, move F T w = S

theorem loss_extend (shape : Uniform A m) (active : SomeLoss F A)
    (slow : Slow F A k) (marks : PairMarks A P) :
    ∃ Y R, Uniform Y m ∧ (∀ U ∈ Y, From F A U) ∧ PairMarks Y R ∧
      R.card = P.card + (k - 1) := by
  obtain ⟨S, hs, lose⟩ := active
  obtain ⟨v, first, _⟩ := short_exists lose
  obtain ⟨e, two, sub, path⟩ := first.mark
  have long := slow _ hs _ first.loss
  let I := Icc 1 (k - 1)
  let B := slot F e v
  let U := slot F S v
  have count : I.card = k - 1 := by rw [show I = Icc 1 (k - 1) from rfl, Nat.card_Icc]; omega
  have size (i : ℕ) (hi : i ∈ I) : (B i).card = 2 :=
    (slot_size path (mem_Icc.mp hi).1).trans two
  have fits (i : ℕ) (_ : i ∈ I) : B i ⊆ U i := image_mono _ sub
  have order (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (incl : B j ⊆ U i) : i ≤ j := by
    obtain ⟨pi, li⟩ := mem_Icc.mp hi
    obtain ⟨pj, lj⟩ := mem_Icc.mp hj
    have loss := loss_of_subset incl (path.suffix pj).loss
    have bound := (first.suffix pi).least _ loss
    rw [List.length_drop, List.length_drop] at bound
    omega
  have fresh : ∀ f ∈ I.image B, ∀ T ∈ A, ¬f ⊆ T := by
    intro f hf T ht contains
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
    obtain ⟨pi, li⟩ := mem_Icc.mp hi
    have impossible := slow _ ht _ (loss_of_subset contains (path.suffix pi).loss)
    rw [List.length_drop] at impossible
    omega
  obtain ⟨newMarks, num⟩ := ordered_marks size fits order
  obtain ⟨joined, total⟩ := marks.append newMarks fresh
  refine ⟨_, _, ?_, ?_, joined, by rw [total, num, count]⟩
  · intro T ht
    rcases mem_union.mp ht with old | new
    · exact shape _ old
    obtain ⟨i, hi, rfl⟩ := mem_image.mp new
    exact (slot_size first (mem_Icc.mp hi).1).trans (shape _ hs)
  · intro T ht
    rcases mem_union.mp ht with old | new
    · exact ⟨T, old, [], move_nil ..⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp new
    exact ⟨S, hs, v.take (v.length - i), rfl⟩

/-- A bound on the number of pair marks in any eligible family of rows. -/
def Capacity (eligible : Finset Q → Prop) (m M : ℕ) : Prop :=
  ∀ Y, Uniform Y m → (∀ T ∈ Y, eligible T) → PairBudget Y M

theorem full_capacity [Fintype Q] (eligible : Finset Q → Prop) (m : ℕ) :
    Capacity eligible m ((Fintype.card Q - m + 2).choose 2) :=
  fun _ shape _ _ marks ↦ marks.frankl shape

theorem loss_capacity (shape : Uniform A m) (active : SomeLoss F A) (slow : Slow F A k)
    (marks : PairMarks A P) (available : Capacity (From F A) m M) :
    P.card + (k - 1) ≤ M := by
  obtain ⟨Y, R, shape', reached, grow, eq⟩ := loss_extend shape active slow marks
  exact eq.symm.trans_le (available Y shape' reached R grow)

#print axioms PairMarks.frankl
#print axioms loss_extend
#print axioms loss_capacity

end Cerny204.Wide
