/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Uncovered179

/-!
# Every active point descends from an omission and can be covered on its own orbit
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

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny178.Peak

variable {Y₀ : Finset Q}

theorem field_path (active : z ∈ field δ b v Y₀ 0) :
    ∃ j ∈ univ \ out δ [b], ∃ l < Fintype.card Q, (δ b)^[l] j = z := by
  by_contra! no
  have grow (l : ℕ) (le : l ≤ Fintype.card Q) :
      ∃ j, (δ b)^[l] j = z ∧ j ∈ field δ b v Y₀ l := by
    induction l with
    | zero => exact ⟨z,rfl,active⟩
    | succ l ih =>
      obtain ⟨j,hj,mem⟩ := ih (by omega)
      have present : j ∈ out δ [b] := by
        by_contra miss
        exact no j (mem_sdiff.mpr ⟨mem_univ _,miss⟩) l le hj
      obtain ⟨i,_,rfl⟩ := mem_go.mp present
      exact ⟨i,hj,field_step.mpr mem⟩
  obtain ⟨j,_,hj⟩ := grow _ le_rfl
  rw [field_end] at hj
  exact notMem_empty _ hj

def trail (δ : A → Q → Q) (b : A) (i : Q) : Finset Q :=
  univ.filter fun z ↦ ∃ l : ℕ, (δ b)^[l] i = z

omit [DecidableEq Q] in
theorem trail_mem (δ : A → Q → Q) (b : A) (i : Q) :
    i ∈ trail δ b i := mem_filter.mpr ⟨mem_univ _,0,rfl⟩

theorem trail_pair (S : Finset Q) (hi : i ∈ S) (hj : j ∈ S)
    (eq : univ \ out δ [b] = {i,j})
    (left : Joins δ M H (trail δ b i) i) (right : Joins δ M H (trail δ b j) j)
    (v : List A) (Y₀ : Finset Q) (w : List A) :
    PairCover δ M H (field δ b v Y₀ 0 ∩ out δ w) S i j := by
  refine ⟨_,_,trail_mem δ b i,trail_mem δ b j,left,right,?_⟩
  intro z hz
  obtain ⟨a,no⟩ := mem_sdiff.mp hz
  obtain ⟨k,hk,l,_,rfl⟩ := field_path (mem_inter.mp a).1
  rw [eq,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact mem_union_left _ (mem_erase.mpr ⟨fun h ↦ no (h.symm ▸ hi),
      mem_filter.mpr ⟨mem_univ _,l,rfl⟩⟩)
  exact mem_union_right _ (mem_erase.mpr ⟨fun h ↦ no (h.symm ▸ hj),
    mem_filter.mpr ⟨mem_univ _,l,rfl⟩⟩)

omit [DecidableEq Q] in
theorem trail_fixed (h : Fintype.card Q ≤ H)
    (fixed : δ b ((δ b)^[Fintype.card Q] i) = (δ b)^[Fintype.card Q] i) :
    Joins δ 1 H (trail δ b i) i := by
  let w := List.replicate (Fintype.card Q) b
  refine ⟨{w},by simp,?_,?_⟩
  · intro u hu
    rw [mem_singleton] at hu
    simpa [hu,w] using h
  intro z hz
  obtain ⟨l,rfl⟩ := (mem_filter.mp hz).2
  refine ⟨w,mem_singleton_self _,?_⟩
  rw [show w = List.replicate (Fintype.card Q) b from rfl,reps,reps,
    ← iterate_add_apply,Nat.add_comm,iterate_add_apply]
  exact (show IsFixedPt _ _ from fixed).iterate l

#print axioms field_path
#print axioms trail_pair
#print axioms trail_fixed

end Cerny179.Priced
