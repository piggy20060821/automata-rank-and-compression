/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SignedTest179

/-!
# A connected family of balanced pairs over any fixed rank defect
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

def Cross (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (e : ℝ) (S : Finset Q) :=
  ∀ U ⊆ S, U.Nonempty → U ≠ S →
    ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ Balanced δ f L e i j

def edge (i j z : Q) : ℝ :=
  (if z = i then 1 else 0) - (if z = j then 1 else 0)

def Edges (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (e : ℝ) (S : Finset Q)
    (D : Q → ℝ) :=
  ∃ i ∈ S, ∃ j ∈ S, D = edge i j ∧ Balanced δ f L e i j

omit [Fintype Q] in
theorem edge_dark (hi : z ≠ i) (hj : z ≠ j) : edge i j z = 0 := by
  simp [edge,hi,hj]

theorem edge_two (a : Q → Q) (i j : Q) :
    (visiblePeriods a (edge i j)).card ≤ 2 := by
  apply (visiblePeriods_card a (edge i j)).trans
  apply le_trans (b := ({i,j} : Finset Q).card)
  · apply card_le_card
    intro z hz
    by_contra bad
    rw [mem_insert,mem_singleton] at bad
    exact (mem_filter.mp hz).2 (edge_dark (not_or.mp bad).1 (not_or.mp bad).2)
  by_cases eq : i = j
  · simp [eq]
  rw [card_pair eq]

theorem Balanced.edge_quiet (h : Balanced δ f L e i j) : QuietRow δ f L e (edge i j) := by
  intro u lu
  simpa [reading,edge,mul_sub,sum_sub_distrib] using h u lu

omit [Fintype Q] in
theorem edge_front (hi : i ∈ U) (hj : j ∉ U) (dj : Disjoint U V) :
    Faces (edge i j) U V := by
  have ne : i ≠ j := fun eq ↦ hj (eq ▸ hi)
  refine ⟨?_,?_,Or.inl ⟨i,hi,by simp [edge,ne]⟩⟩
  · intro z hz
    have a : z ≠ j := fun eq ↦ hj (eq ▸ hz)
    simp [edge,a]; split <;> norm_num
  intro z hz
  have a : z ≠ i := fun eq ↦ disjoint_left.mp dj hi (eq ▸ hz)
  simp [edge,a]; split <;> norm_num

omit [Fintype Q] in
theorem edge_back (hj : j ∈ V) (hi : i ∉ V) (dj : Disjoint U V) :
    Faces (edge i j) U V := by
  have ne : j ≠ i := fun eq ↦ hi (eq ▸ hj)
  refine ⟨?_,?_,Or.inr ⟨j,hj,by simp [edge,ne]⟩⟩
  · intro z hz
    have a : z ≠ j := fun eq ↦ disjoint_left.mp dj (eq ▸ hz) hj
    simp [edge,a]; split <;> norm_num
  intro z hz
  have a : z ≠ i := fun eq ↦ hi (eq ▸ hz)
  simp [edge,a]; split <;> norm_num

theorem Cross.separates (h : Cross δ f L e S) (wide : d < S.card) :
    Separates (Edges δ f L e S) S d := by
  intro U V s t dis live cap cap'
  by_cases u : U.Nonempty
  · have ne : U ≠ S := fun q ↦ wide.not_ge (by rwa [← q])
    obtain ⟨i,hi,j,hj,no,ok⟩ := h U s u ne
    exact ⟨_,⟨i,s hi,j,hj,rfl,ok⟩,edge_front hi no dis⟩
  have v : V.Nonempty := by
    obtain ⟨z,hz⟩ := live
    exact ⟨z,(mem_union.mp hz).resolve_left fun m ↦ u ⟨z,m⟩⟩
  have ne : V ≠ S := fun q ↦ wide.not_ge (by rwa [← q])
  obtain ⟨j,hj,i,hi,no,ok⟩ := h V t v ne
  exact ⟨_,⟨i,hi,j,t hj,rfl,ok.symm⟩,edge_back hj no dis⟩

/-- The paths in the comparison graph can be arbitrarily long.
The estimate does not add the errors of a chain of comparisons. -/
theorem Cross.isolate (h : Cross δ f (L+6*Fintype.card Q) e S)
    (wide : d < S.card) (defect : Fintype.card Q ≤ (out δ [b]).card+d)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (time : Fintype.card Q ≤ L) (tiny : 8*e < β) :
    ∀ z ∈ S, z ∈ periodicPts (δ b) ∧ Alone δ b z := by
  apply (h.separates wide).isolate (K:=2) (e:=e) (L:=L) _ _ _ defect sc nn mf time
    (by norm_num; exact tiny)
  · rintro D ⟨i,hi,j,hj,rfl,_⟩ z hz
    exact edge_dark (fun eq ↦ hz (eq.symm ▸ hi)) (fun eq ↦ hz (eq.symm ▸ hj))
  · rintro D ⟨i,_,j,_,rfl,_⟩
    exact edge_two _ _ _
  rintro D ⟨i,_,j,_,rfl,ok⟩
  exact ok.edge_quiet

#print axioms Cross.separates
#print axioms Cross.isolate

end Cerny179.Priced
