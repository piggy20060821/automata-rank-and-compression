/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Initial146

/-!
# Preparation when some states can never return to the designated set
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

def Returns (δ : A → Q → Q) (P : Finset Q) (x : Q) := ∃ w, run δ w x ∈ P

open scoped Classical in
def stop (δ : A → Q → Q) (P : Finset Q) (a : A) (x : Q) :=
  if Returns δ P x then δ a x else x

def base (δ : A → Q → Q) (P : Finset Q) : Finset Q := by
  classical
  exact P ∪ (univ.filter fun x ↦ ¬ Returns δ P x)

theorem mem_base : x ∈ base δ P ↔ x ∈ P ∨ ¬ Returns δ P x := by
  classical
  simp [base]

section
omit [Fintype Q] [DecidableEq Q]

theorem orig (hx : x ∈ P) (δ : A → Q → Q) : Returns δ P x := ⟨[],hx⟩

theorem still (hx : ¬ Returns δ P x) (w : List A) : run (stop δ P) w x = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [run_cons,show stop δ P a x = x by simp [stop,hx]]
    exact ih

theorem use_old (h : Returns δ P (run δ w x)) : run (stop δ P) w x = run δ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have r : Returns δ P x := by
      obtain ⟨z,hz⟩ := h
      exact ⟨(a::w)++z,by rw [run_cat]; exact hz⟩
    rw [run_cons,run_cons,show stop δ P a x = δ a x by simp [stop,r]]
    exact ih h

theorem use_new (h : run (stop δ P) w x ∈ P) :
    run (stop δ P) w x = run δ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    have r : Returns δ P x := by
      by_contra b
      rw [still b] at h
      exact b (orig h δ)
    rw [run_cons,show stop δ P a x = δ a x by simp [stop,r]] at h ⊢
    exact ih h
end

theorem avoid_equiv (δ : A → Q → Q) (P : Finset Q) (w : List A) :
    base δ P ⊆ out (stop δ P) w ↔ P ⊆ out δ w := by
  constructor
  · intro h x hx
    obtain ⟨y,_,hy⟩ := mem_go.mp (h (mem_base.mpr (Or.inl hx)))
    exact mem_go.mpr ⟨y,mem_univ _,(use_new (show run (stop δ P) w y ∈ P
      by rwa [hy])).symm.trans hy⟩
  intro h x hx
  rcases mem_base.mp hx with m|b
  · obtain ⟨y,_,hy⟩ := mem_go.mp (h m)
    exact mem_go.mpr ⟨y,mem_univ _,(use_old (δ:=δ) (P:=P) (w:=w) (x:=y)
      (by rw [hy]; exact orig m _)).trans hy⟩
  exact mem_go.mpr ⟨x,mem_univ _,still b _⟩

theorem root_base (root : Root δ P) : Root (stop δ P) (base δ P) := by
  intro x
  by_cases h : Returns δ P x
  · obtain ⟨w,hw⟩ := root x
    obtain ⟨y,m,hy⟩ := mem_go.mp hw
    exact ⟨w,mem_go.mpr ⟨y,mem_base.mpr (.inl m),(use_old (P:=P)
      (w:=w) (x:=y) (δ:=δ) (by rwa [hy])).trans hy⟩⟩
  exact ⟨[],by rw [go_nil]; exact mem_base.mpr (.inr h)⟩

theorem inward_base (δ : A → Q → Q) (P : Finset Q) :
    Inward (stop δ P) (base δ P) := by
  intro x
  by_cases h : Returns δ P x
  · obtain ⟨w,m⟩ := h
    refine ⟨w,mem_base.mpr (.inl ?_)⟩
    rw [use_old (orig m δ)]
    exact m
  exact ⟨[],mem_base.mpr (.inr h)⟩

theorem rooted (root : Root δ P) (possible : CanMiss δ P) :
    Miss δ P (allowance (size P)) := by
  have can : CanMiss (stop δ P) (base δ P) := by
    obtain ⟨w,h⟩ := possible
    exact ⟨w,mt (avoid_equiv δ P w).mp h⟩
  have sub : P ⊆ base δ P := fun _ x ↦ mem_base.mpr (.inl x)
  have e : size (base δ P) ≤ size P := by unfold size; have := card_le_card sub; omega
  obtain ⟨w,l,h⟩ := both_fine (root_base root) (inward_base _ _) can
  exact ⟨w,l.trans (allowance_mono e),mt (avoid_equiv δ P w).mpr h⟩

#print axioms rooted

end Cerny146
