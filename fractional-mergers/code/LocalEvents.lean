/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Coins

/-!
# Independent requirements on disjoint sets of positions
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V] {p : ℝ}

theorem avg_const (p c : ℝ) : average (V:=V) p (fun _ ↦ c) = c :=
  event_const _ _ _ _

theorem avg_le (hp : Coin p) {f g : Finset V → ℝ} (le : ∀ A, f A ≤ g A) :
    average p f ≤ average p g := event_le _ _ hp le

theorem avg_sum {I : Type*} (p : ℝ) (s : Finset I) (f : I → Finset V → ℝ) :
    average p (fun A ↦ ∑ i ∈ s, f i A) = ∑ i ∈ s, average p (f i) := event_sum _ _ _ _ _

theorem complement (p : ℝ) (E : Finset V → Prop) :
    average p (fun A ↦ mark (¬ E A)) = 1 - average p (fun A ↦ mark (E A)) := by
  have h : (fun A ↦ mark (¬ E A)) = fun A ↦ 1 - mark (E A) := by
    funext A
    unfold mark
    by_cases z : E A <;> simp [z]
  rw [h,average,event_sub,event_const]
  rfl

def Uses (S : Finset V) (E : Finset V → Prop) :=
  ∀ x ∉ S, ∀ A, E (insert x A) ↔ E A

theorem conjunction {I : Type*} (p : ℝ) (s : Finset I) (D : I → Finset V)
    (E : I → Finset V → Prop) (loc : ∀ i, Uses (D i) (E i))
    (pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    average p (fun A ↦ mark (∀ i ∈ s, E i A)) =
      ∏ i ∈ s, average p (fun A ↦ mark (E i A)) := by
  induction s using Finset.induction_on with
  | empty => simp [mark,avg_const]
  | @insert i s no ih =>
    have local₁ : Local (D i) (fun A ↦ mark (E i A)) := by
      intro x hx A
      simp only [loc i x hx A]
    have local₂ : Local (s.biUnion D) (fun A ↦ mark (∀ j ∈ s, E j A)) := by
      intro x hx A
      have e : (∀ j ∈ s, E j (insert x A)) ↔ ∀ j ∈ s, E j A :=
        forall_congr' (fun j ↦ forall_congr' fun hj ↦
          loc j x (fun xm ↦ hx (mem_biUnion.mpr ⟨j,hj,xm⟩)) A)
      simp only [e]
    have sep : Disjoint (D i) (s.biUnion D) := by
      apply disjoint_left.mpr
      intro x xi xs
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp xs
      have ne : i ≠ j := by rintro rfl; contradiction
      exact disjoint_left.mp (pair i (mem_insert_self ..) j (mem_insert_of_mem hj) ne) xi hx
    have tail := ih (fun _ hi _ hj ↦ pair _ (mem_insert_of_mem hi) _ (mem_insert_of_mem hj))
    have factor : (fun A ↦ mark (∀ j ∈ insert i s, E j A)) =
        fun A ↦ mark (E i A) * mark (∀ j ∈ s, E j A) := by
      funext A
      by_cases u : E i A <;> simp [mark,u]
    rw [factor,prod_insert no,← tail]
    exact independent _ _ _ local₁ local₂ sep

omit [Fintype V] [DecidableEq V] in
theorem singles (s : Finset V) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint ({i}:Finset V) {j} := by
  intro i _ j _ ne
  simp [ne]

theorem all_present (p : ℝ) (s : Finset V) :
    average p (fun A ↦ mark (∀ x ∈ s, x ∈ A)) = p^s.card := by
  have loc (x : V) : Uses {x} (fun A ↦ x ∈ A) := by
    intro y hy A
    have h := mt mem_singleton.mpr hy
    simp [Ne.symm h]
  rw [conjunction p s (fun x ↦ {x}) (fun x A ↦ x ∈ A) loc (singles _)]
  simp [count_present]

theorem all_missing (p : ℝ) (s : Finset V) :
    average p (fun A ↦ mark (∀ x ∈ s, x ∉ A)) = (1-p)^s.card := by
  have loc (x : V) : Uses {x} (fun A ↦ x ∉ A) := by
    intro y hy A
    have h := mt mem_singleton.mpr hy
    simp [Ne.symm h]
  rw [conjunction p s (fun x ↦ {x}) (fun x A ↦ x ∉ A) loc (singles _)]
  simp only [complement p (fun A ↦ _ ∈ A),count_present,prod_const]

end Binary
end Cerny195
