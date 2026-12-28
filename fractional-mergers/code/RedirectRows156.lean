/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# Packing large induced matchings as edge-disjoint triangles
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open SimpleGraph.TripartiteFromTriangles

variable {Q : Type*} {C : Q → Q → Prop} {q : ℕ}

/-- An induced matching in a bipartite relation on two copies of Q. -/
structure Row (C : Q → Q → Prop) (P : Finset (Q × Q)) : Prop where
  cheap : ∀ p ∈ P, C p.1 p.2
  cross : ∀ p ∈ P, ∀ r ∈ P, C p.1 r.2 → p = r

/-- A family of rows with a third coordinate to distinguish the rows. -/
structure Table (C : Q → Q → Prop) (T : Finset (Q × Q × Q)) : Prop where
  cheap : ∀ {a b z}, (a,b,z) ∈ T → C a b
  cross : ∀ {a b z x y}, (a,b,z) ∈ T → (x,y,z) ∈ T → C a y → a=x ∧ b=y
  unique : ∀ {a b z w}, (a,b,z) ∈ T → (a,b,w) ∈ T → z=w

variable {T : Finset (Q × Q × Q)}

theorem Table.explicit (h : Table C T) : ExplicitDisjoint T where
  inj₀ _ _ _ _ m n := (h.cross m n (h.cheap m)).1
  inj₁ _ _ _ _ m n := (h.cross m n (h.cheap n)).2
  inj₂ _ _ _ _ m n := h.unique m n

theorem Table.exact_triangles (h : Table C T) : NoAccidental T where
  eq_or_eq_or_eq _ _ _ _ _ _ m n r := Or.inl (h.cross n m (h.cheap r)).1

variable [DecidableEq Q]

def pairs (T : Finset (Q × Q × Q)) : Finset (Q × Q) :=
  T.image fun p ↦ (p.1,p.2.1)

def add (T : Finset (Q × Q × Q)) (z : Q) (P : Finset (Q × Q)) :=
  T ∪ P.image fun p ↦ (p.1,p.2,z)

theorem mem_add {P : Finset (Q × Q)} {z a b u : Q} :
    (a,b,u) ∈ add T z P ↔ (a,b,u) ∈ T ∨ (a,b) ∈ P ∧ z = u := by
  simp [add]

theorem Table.more {P : Finset (Q × Q)} {z : Q} (h : Table C T)
    (g : Row C P) (fresh : ∀ a b, (a,b,z) ∉ T)
    (new : ∀ p ∈ P, p ∉ pairs T) :
    Table C (add T z P) := by
  have old : ∀ {a b u}, (a,b,u) ∈ T → (a,b) ∈ pairs T :=
    fun {a b u} m ↦ mem_image.mpr ⟨(a,b,u),m,rfl⟩
  constructor
  · intro a b u m
    rcases mem_add.mp m with m|⟨m,_⟩
    · exact h.cheap m
    · exact g.cheap _ m
  · intro a b u x y m n c
    rcases mem_add.mp m with m|⟨hm,rfl⟩ <;> rcases mem_add.mp n with n|⟨hn,e⟩
    · exact h.cross m n c
    · subst u
      exact (fresh a b m).elim
    · exact (fresh x y n).elim
    · exact Prod.mk.inj (g.cross _ hm _ hn c)
  · intro a b u v m n
    rcases mem_add.mp m with m|⟨m,e⟩ <;> rcases mem_add.mp n with n|⟨n,f⟩
    · exact h.unique m n
    · exact (new _ n (old m)).elim
    · exact (new _ m (old n)).elim
    · exact e.symm.trans f

theorem card_add (P : Finset (Q × Q)) {z : Q} (fresh : ∀ a b, (a,b,z) ∉ T) :
    (add T z P).card = T.card + P.card := by
  have inj : Function.Injective (fun p : Q × Q ↦ (p.1,p.2,z)) := by
    rintro ⟨a,b⟩ ⟨x,y⟩ e
    simp at e
    exact Prod.ext e.1 e.2
  unfold add
  rw [card_union_of_disjoint,card_image_of_injective _ inj]
  rw [disjoint_left]
  intro p m n
  obtain ⟨r,_,rfl⟩ := mem_image.mp n
  exact fresh _ _ m

theorem tables [Fintype Q]
    (make : ∀ B : Finset (Q × Q), B.card ≤ Fintype.card Q * q →
       ∃ P : Finset (Q × Q), Row C P ∧ P.card = q ∧ ∀ p ∈ P, p ∉ B) (Z : Finset Q) :
    ∃ T : Finset (Q × Q × Q), Table C T ∧ T.card = Z.card*q ∧
       ∀ {a b z}, (a,b,z) ∈ T → z ∈ Z := by
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨∅,by constructor <;> simp,by simp,by simp⟩
  | @insert z Z hz ih =>
    obtain ⟨T,h,c,m⟩ := ih
    have bill : (pairs T).card ≤ Fintype.card Q * q := by
      refine card_image_le.trans ?_
      rw [c]
      exact Nat.mul_le_mul_right q (card_le_univ _)
    obtain ⟨P,r,e,f⟩ := make _ bill
    have n : ∀ a b, (a,b,z) ∉ T := fun _ _ s ↦ hz (m s)
    refine ⟨add T z P,h.more r n f,?_,?_⟩
    · rw [card_add P n,c,e,card_insert_of_notMem hz,Nat.succ_mul]
    · intro a b u h
      rcases mem_add.mp h with h|⟨_,rfl⟩
      · exact mem_insert_of_mem (m h)
      · exact mem_insert_self _ _

#print axioms tables

end Cerny156.Crossing
