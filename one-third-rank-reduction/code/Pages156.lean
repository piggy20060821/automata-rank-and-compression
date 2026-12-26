/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sheets156

/-!
# A different list of possible endpoints for every matching
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Book

open Finset Cerny156.Crossing SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical
variable {Q : Type*} [DecidableEq Q] {q d n m D : ℕ} {C : Q → Q → Prop}
    {B P : Finset (Q × Q)} {Good : Finset Q → Prop} {X Y Z : Finset Q}
    {T : Finset (Q × Q × Q)}

theorem Pages.more {z : Q} (h : Pages C Good T)
    (g : Sheet C (pairs T) Y P) (gy : Good Y) (fresh : ∀ a b, (a,b,z) ∉ T) :
    Pages C Good (add T z P) := by
  have old : ∀ {a b u}, (a,b,u) ∈ T → (a,b) ∈ pairs T :=
    fun {a b u} m ↦ mem_image.mpr ⟨(a,b,u),m,rfl⟩
  constructor
  · constructor
    · intro a b u x m n
      rcases mem_add.mp m with m|⟨m,e⟩ <;> rcases mem_add.mp n with n|⟨n,f⟩
      · exact h.explicit.inj₀ m n
      · subst u; exact (fresh _ _ m).elim
      · subst u; exact (fresh _ _ n).elim
      exact (Prod.mk.inj (g.right m n rfl)).1
    · intro a b u y m n
      rcases mem_add.mp m with m|⟨m,e⟩ <;> rcases mem_add.mp n with n|⟨n,f⟩
      · exact h.explicit.inj₁ m n
      · subst u; exact (fresh _ _ m).elim
      · subst u; exact (fresh _ _ n).elim
      exact (Prod.mk.inj (g.left m n rfl)).2
    intro a b u t m n
    rcases mem_add.mp m with m|⟨m,e⟩ <;> rcases mem_add.mp n with n|⟨n,f⟩
    · exact h.explicit.inj₂ m n
    · exact ((g.edge _ n).2.2.2 (old m)).elim
    · exact ((g.edge _ m).2.2.2 (old n)).elim
    exact e.symm.trans f
  · intro a b u m
    rcases mem_add.mp m with m|⟨m,_⟩
    · exact h.cheap m
    exact (g.edge _ m).2.2.1
  intro u
  by_cases e : z = u
  · subst u
    refine ⟨Y,gy,?_⟩
    intro a b m
    have n := g.edge _ ((mem_add.mp m).resolve_left (fresh _ _)).1
    exact ⟨n.1,n.2.1⟩
  obtain ⟨X,i,k⟩ := h.cuts u
  exact ⟨X,i,fun {_ _} m ↦ k ((mem_add.mp m).resolve_right (fun n ↦ e n.2))⟩

theorem pages [Fintype Q]
    (bad : ∀ B : Finset (Q × Q), B.card ≤ Fintype.card Q*q →
      ∃ Y, Good Y ∧ ¬Covered C B Y q) (Z : Finset Q) :
    ∃ T : Finset (Q × Q × Q), Pages C Good T ∧ T.card = Z.card*q ∧
       ∀ {a b z}, (a,b,z) ∈ T → z ∈ Z := by
  induction Z using Finset.induction_on with
  | empty =>
    obtain ⟨Y,m,_⟩ := bad ∅ (by simp)
    exact ⟨∅,⟨⟨by simp,by simp,by simp⟩,by simp,fun _ ↦ ⟨Y,m,by simp⟩⟩,by simp,by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨T,h,e,g⟩ := ih
    have cap : (pairs T).card ≤ Fintype.card Q*q :=
      card_image_le.trans (e.le.trans (Nat.mul_le_mul_right _ (card_le_univ _)))
    obtain ⟨Y,gy,o⟩ := bad _ cap
    obtain ⟨P,s,d⟩ := find_sheet o
    have fresh : ∀ a b, (a,b,z) ∉ T := fun _ _ m ↦ hz (g m)
    refine ⟨_,h.more s gy fresh,?_,?_⟩
    · rw [card_add _ fresh,e,d,card_insert_of_notMem hz,Nat.succ_mul]
    intro a b u m
    rcases mem_add.mp m with n|⟨_,rfl⟩
    · exact mem_insert_of_mem (g n)
    exact mem_insert_self _ _

#print axioms pages

end Book

end Cerny156
