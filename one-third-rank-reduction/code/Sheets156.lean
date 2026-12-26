/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectDensity156

/-!
# Packing disjoint matchings from different physical images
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

structure Sheet (C : Q → Q → Prop) (B : Finset (Q × Q)) (Y : Finset Q)
    (P : Finset (Q × Q)) : Prop where
  edge : ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ C p.1 p.2 ∧ p ∉ B
  left : Set.InjOn (Prod.fst : Q × Q → Q) (P : Set (Q × Q))
  right : Set.InjOn (Prod.snd : Q × Q → Q) (P : Set (Q × Q))

def Covered (C : Q → Q → Prop) (B : Finset (Q × Q)) (Y : Finset Q) (q : ℕ) :=
  ∃ U ⊆ Y, U.card ≤ 2*q ∧ ∀ x ∈ Y, ∀ y ∈ Y, C x y → (x,y) ∉ B → x ∈ U ∨ y ∈ U

omit [DecidableEq Q] in
theorem find_sheet (bad : ¬ Covered C B Y q) : ∃ P, Sheet C B Y P ∧ P.card = q := by
  classical
  induction q with
  | zero => exact ⟨∅,⟨by simp,by simp,by simp⟩,rfl⟩
  | succ q ih =>
    have h : ¬Covered C B Y q := by
      rintro ⟨U,a,b,c⟩
      exact bad ⟨U,a,by omega,c⟩
    obtain ⟨P,r,e⟩ := ih h
    let U := P.image Prod.fst ∪ P.image Prod.snd
    have s : U ⊆ Y := by
      refine union_subset ?_ ?_
      · intro x m
        obtain ⟨p,b,rfl⟩ := mem_image.mp m
        exact (r.edge p b).1
      intro x m
      obtain ⟨p,b,rfl⟩ := mem_image.mp m
      exact (r.edge p b).2.1
    have k : U.card ≤ 2*(q+1) := by
      have d := (card_union_le (P.image Prod.fst) (P.image Prod.snd)).trans
        (Nat.add_le_add card_image_le card_image_le)
      unfold U
      omega
    unfold Covered at bad
    push Not at bad
    obtain ⟨x,a,y,b,c,j,u,t⟩ := bad U s k
    have l : ∀ p ∈ P, p.1 ≠ x := fun p m z ↦
      u (mem_union_left _ (mem_image.mpr ⟨p,m,z⟩))
    have g : ∀ p ∈ P, p.2 ≠ y := fun p m z ↦
      t (mem_union_right _ (mem_image.mpr ⟨p,m,z⟩))
    refine ⟨insert (x,y) P,⟨?_,?_,?_⟩,?_⟩
    · intro p m
      rcases mem_insert.mp m with rfl | w
      · exact ⟨a,b,c,j⟩
      exact r.edge _ w
    · intro v a z b d
      rcases mem_insert.mp a with rfl|a <;> rcases mem_insert.mp b with rfl|b
      · rfl
      · exact (l _ b d.symm).elim
      · exact (l _ a d).elim
      exact r.left a b d
    · intro v a z b d
      rcases mem_insert.mp a with rfl|a <;> rcases mem_insert.mp b with rfl|b
      · rfl
      · exact (g _ b d.symm).elim
      · exact (g _ a d).elim
      exact r.right a b d
    exact (card_insert_of_notMem (show (x,y) ∉ P from fun m ↦ l _ m rfl)).trans
      (congrArg Nat.succ e)

structure Pages (C : Q → Q → Prop) (Good : Finset Q → Prop)
    (T : Finset (Q × Q × Q)) : Prop where
  explicit : ExplicitDisjoint T
  cheap : ∀ {a b z}, (a,b,z) ∈ T → C a b
  cuts : ∀ z, ∃ Y, Good Y ∧ ∀ {a b}, (a,b,z) ∈ T → a ∈ Y ∧ b ∈ Y

#print axioms find_sheet

end Book

end Cerny156
