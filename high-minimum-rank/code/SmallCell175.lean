/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pay175

/-!
# One small kernel cell suffices for every target defect
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

/-- Only pairs on the same side need to be cheap. -/
def Split (δ : A → Q → Q) (C : Finset Q) (b : ℕ) (c : Q → Bool) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → c x = c y → MeetBy δ b x y

omit [Fintype Q] [DecidableEq Q] in
theorem Split.reader {c : Q → Bool} (h : Split δ C b c) (m : C.Nonempty) :
    ∃ f : Q → ℚ, Reads δ C b f := by
  let f (x : Q) : ℚ := if x ∈ C then (if c x then 1 else -1) else 0
  obtain ⟨x,hx⟩ := m
  refine ⟨f,⟨x,hx,?_⟩,fun x ho => by simp [f,ho],?_⟩
  · cases e : c x <;> simp [f,e,hx]
  · intro u hu v hv _ bad
    have ne : c u ≠ c v := fun e => bad (h hu hv e)
    cases e : c u <;> cases e' : c v <;> simp [f,e,e',hu,hv] at ne ⊢

omit [Fintype Q] in
theorem pair_split (δ : A → Q → Q) (sz : C.card ≤ 2) :
    ∃ c : Q → Bool, Split δ C 0 c := by
  rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 by omega) with h|h|h
  · rw [card_eq_zero.mp h]
    exact ⟨fun _ => true,fun _ m => False.elim (notMem_empty _ m)⟩
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    refine ⟨fun _ => true,?_⟩
    intro u hu v hv _
    rw [mem_singleton.mp hu,mem_singleton.mp hv]
    exact identical ..
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
    refine ⟨fun u => decide (u = x),?_⟩
    intro u hu v hv eq
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    all_goals first | exact identical .. | simp [Ne.symm ne] at eq

/-- On the original action, one split cell of one minimum-rank word. -/
theorem one_cell {c : Q → Bool} (sc : TransitiveAction δ) (least : Least δ z)
    (hy : y ∈ out δ z) (cell : ∀ x, x ∈ C ↔ run δ z x = y)
    (test : Split δ C b c) (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧ w.length ≤ k^2 + k*(b-1) := by
  obtain ⟨x,_,e⟩ := mem_go.mp hy
  obtain ⟨f,h⟩ := test.reader ⟨x,(cell x).mpr e⟩
  exact pay sc (least.once hy cell) h hk

/-- No restriction is placed on the other kernel classes. -/
theorem small_cell (sc : TransitiveAction δ) (least : Least δ z)
    (hy : y ∈ out δ z) (cell : ∀ x, x ∈ C ↔ run δ z x = y)
    (sz : C.card ≤ 2) (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧ w.length ≤ k^2 := by
  obtain ⟨c,test⟩ := pair_split δ sz
  simpa using one_cell sc least hy cell test hk

#print axioms one_cell
#print axioms small_cell

end Cerny175
