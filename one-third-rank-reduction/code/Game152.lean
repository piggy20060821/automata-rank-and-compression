/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Access151

/-!
# Nested choices with a budget in actual words
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

universe uQ
variable {Q : Type uQ} {G : ℕ → Finset Q → Prop} {H : Finset Q → Prop}
    {X Y Z P U R C D : Finset Q} {x y : Q} {n m k : ℕ}

def Hits (H : Finset Q → Prop) (R : Finset Q) :=
  ∀ ⦃C⦄, H C → ∃ x ∈ R, x ∈ C

structure Game (H : Finset Q → Prop) (G : ℕ → Finset Q → Prop) : Prop where
  down : ∀ ⦃n m R⦄, m ≤ n → G n R → G m R
  hits : ∀ ⦃n R⦄, G n R → Hits H R
  cover : ∀ x, ∃ C, H C ∧ x ∈ C
  select : ∀ ⦃n R x⦄, G (n+1) R → x ∈ R → ∃ Y, G n Y ∧ Y ⊆ R ∧ x ∈ Y ∧
    ∀ ⦃C⦄, H C → x ∈ C → ∀ y ∈ Y, y ∈ C → y = x

def Fixed (H : Finset Q → Prop) (R : Finset Q) (x : Q) : Prop :=
  ∀ ⦃Y⦄, Y ⊆ R → Hits H Y → (x ∈ Y ↔ x ∈ R)

theorem Fixed.down (f : Fixed H R x) (s : Y ⊆ R) (h : Hits H Y) : Fixed H Y x := by
  intro Z l t
  exact (f (l.trans s) t).trans (f s h).symm

theorem Fixed.absent (h : x ∉ R) : Fixed H R x := by
  intro Y u _
  exact ⟨fun m ↦ u m,fun m ↦ (h m).elim⟩

theorem Game.fix (g : Game H G) (h : G (n+1) R) (x : Q) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ Fixed H Y x ∧ (x ∈ Y ↔ x ∈ R) := by
  by_cases a : x ∈ R
  · obtain ⟨Y,j,s,m,p⟩ := g.select h a
    obtain ⟨C,c,r⟩ := g.cover x
    refine ⟨Y,j,s,?_,iff_of_true m a⟩
    intro Z l t
    obtain ⟨z,k,f⟩ := t c
    exact iff_of_true ((p c r z (l k) f) ▸ k) m
  exact ⟨R,g.down (Nat.le_succ n) h,Subset.rfl,Fixed.absent a,Iff.rfl⟩

theorem Game.fix_all (g : Game H G) (h : G (n+P.card) R) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ ∀ x ∈ P, Fixed H Y x := by
  classical
  induction P using Finset.induction_on generalizing R with
  | empty => exact ⟨R,by simpa using h,Subset.rfl,by simp⟩
  | @insert x P a ih =>
    rw [card_insert_of_notMem a,← Nat.add_assoc] at h
    obtain ⟨Z,b,s,f,_⟩ := g.fix h x
    obtain ⟨Y,c,t,k⟩ := ih b
    refine ⟨Y,c,t.trans s,?_⟩
    intro y m
    rcases mem_insert.mp m with rfl|p
    · exact f.down t (g.hits c)
    exact k y p

def Sparse [DecidableEq Q] (H : Finset Q → Prop) (R : Finset Q) (k : ℕ) : Prop :=
  ∀ ⦃C⦄, H C → (R.filter (fun x ↦ x ∈ C)).card ≤ k

theorem Game.thin [DecidableEq Q] (g : Game H G)
    (h : G (n+m) R) (b : R.card ≤ m*k) :
    ∃ Y, G n Y ∧ Y ⊆ R ∧ Sparse H Y k := by
  induction m generalizing R with
  | zero =>
    rw [Nat.zero_mul] at b
    exact ⟨R,h,Subset.rfl,fun C _ ↦ (card_filter_le ..).trans (by omega)⟩
  | succ m ih =>
    by_cases e : Sparse H R k
    · exact ⟨R,g.down (by omega) h,Subset.rfl,e⟩
    unfold Sparse at e
    push Not at e
    obtain ⟨C,c,l⟩ := e
    obtain ⟨x,p⟩ := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le k) l)
    obtain ⟨a,u⟩ := mem_filter.mp p
    rw [← Nat.add_assoc] at h
    obtain ⟨Z,j,s,_,d⟩ := g.select h a
    have sub : R.filter (fun z ↦ z ∈ C) ⊆ insert x (R \ Z) := by
      intro z w
      obtain ⟨r,t⟩ := mem_filter.mp w
      by_cases v : z ∈ Z
      · exact mem_insert.mpr (.inl (d c u z v t))
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨r,v⟩)
    have o := (card_le_card sub).trans (card_insert_le ..)
    have z := card_le_card s
    rw [card_sdiff_of_subset s] at o
    rw [Nat.succ_mul] at b
    obtain ⟨Y,r,t,p⟩ := ih j (by omega)
    exact ⟨Y,r,t.trans s,p⟩

#print axioms Game.thin

end Cerny152
