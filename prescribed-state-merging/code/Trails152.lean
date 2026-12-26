/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Budget152

/-!
# A bounded number of transient paths with explicit initial segments
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

variable [Fintype Q] [DecidableEq Q] {A : Type*} {δ : A → Q → Q} {a : A}

theorem on_path (u : x ∉ periodicPts (δ a)) :
    ∃ y ∈ holes δ a, ∃ j < Fintype.card Q, (δ a)^[j] y = x := by
  by_contra! e
  have back (j : ℕ) (l : j ≤ Fintype.card Q) : ∃ y, (δ a)^[j] y = x := by
    induction j with
    | zero => exact ⟨x,rfl⟩
    | succ j ih =>
      obtain ⟨y,w⟩ := ih (by omega)
      have h : y ∈ out δ [a] := by
        by_contra c
        exact e y (mem_holes.mpr c) j l w
      obtain ⟨z,rfl⟩ := in_range.mp h
      exact ⟨z,w⟩
  obtain ⟨y,rfl⟩ := back _ le_rfl
  exact u (reaches_periodic _ y)

omit [Fintype Q] [DecidableEq Q] in
theorem path_inj (ns : p^[i] y ∉ periodicPts p) (nt : p^[j] y ∉ periodicPts p)
    (e : p^[i] y = p^[j] y) : i = j := by
  have step {i j : ℕ} (u : p^[i] y ∉ periodicPts p)
      (h : p^[i] y = p^[j] y) (l : i < j) : False := by
    apply u
    apply mk_mem_periodicPts (Nat.sub_pos_of_lt l)
    change p^[j-i] (p^[i] y) = p^[i] y
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,h]
  exact le_antisymm (le_of_not_gt (step nt e.symm)) (le_of_not_gt (step ns e))

def marks (p : Q → Q) (R : Finset Q) (y : Q) (n : ℕ) :=
  (range n).filter (fun i ↦ p^[i] y ∈ R ∧ p^[i] y ∉ periodicPts p)

def top (p : Q → Q) (R : Finset Q) (y : Q) (n m : ℕ) :=
  (marks p R y n).filter (fun i ↦ (marks p R y i).card < m)

omit [Fintype Q] in
theorem top_size (p : Q → Q) (R : Finset Q) (y : Q) (n m : ℕ) :
    (top p R y n m).card ≤ m := by
  by_cases t : (top p R y n m).Nonempty
  · let i := (top p R y n m).max' t
    have e : i ∈ top p R y n m := max'_mem _ _
    have b := (mem_filter.mp e).2
    have sub : top p R y n m ⊆ insert i (marks p R y i) := by
      intro j u
      have g : j ≤ i := le_max' _ _ u
      rcases g.eq_or_lt with h|h
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr h,(mem_filter.mp (mem_filter.mp u).1).2⟩)
    exact ((card_le_card sub).trans (card_insert_le ..)).trans b
  rw [not_nonempty_iff_eq_empty.mp t,card_empty]
  exact Nat.zero_le _

def heads (p : Q → Q) (R X : Finset Q) (n m : ℕ) :=
  X.biUnion (fun y ↦ (top p R y n m).image (fun i ↦ p^[i] y))

omit [Fintype Q] in
theorem heads_size (p : Q → Q) (R X : Finset Q) (n m : ℕ) :
    (heads p R X n m).card ≤ X.card*m :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ card_image_le.trans (top_size ..))

omit [Fintype Q] in
theorem many_marks (u : y ∈ X) (l : i < n) (h : p^[i] y ∈ R)
    (s : p^[i] y ∉ periodicPts p) (f : p^[i] y ∉ heads p R X n m) :
    m ≤ (marks p R y i).card := by
  by_contra! b
  exact f (mem_biUnion.mpr ⟨y,u,mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr l,h,s⟩,b⟩,rfl⟩⟩)

#print axioms on_path
#print axioms heads_size

end Cerny152
