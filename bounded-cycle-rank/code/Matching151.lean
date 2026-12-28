/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Directions151

/-!
# Conflicts between copies of a test difference form a matching
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


structure Setup (δ : A → Q → Q) (S : Finset Q) (v : List A) (z : Q)
    (N T D : ℕ) : Prop where
  win_sc : TransitiveAction δ
  win : Window δ S N T
  sep : Separates δ S D
  col : collapse δ v S z
  available : Required δ S (T+1)
  max : Rigid δ S T (T+v.length)
  low : Fintype.card Q ≤ D
  priced : D+v.length ≤ N
  tall : D ≤ T

variable {z₀ : Q}

theorem Setup.fibre (b : Setup δ S v z₀ N T D) (l : u.length ≤ T) :
    x ∈ inv δ S u ↔ run δ (u++v) x = z₀ := by
  refine ⟨b.col.inv _ _,?_⟩
  intro e
  apply b.max l (w:=u++v) (by rw [List.length_append];omega)
  rw [e]
  exact b.col.inv u

theorem Setup.split (b : Setup δ S v z₀ N T D) (e : SameDiff δ S x y p q)
    (s : x ≠ p) :
    ∃ u : List A, u.length ≤ D ∧ x ∈ inv δ S u ∧ y ∈ inv δ S u ∧
      run δ (u++v) x ≠ run δ (u++v) p := by
  obtain ⟨u,t,m,h⟩ := b.sep s
  have j := e.select (C:=inv δ S u) (T:=D) ⟨u,t,rfl⟩ m h
  exact ⟨u,t,m,j.1,fun g ↦ h ((b.fibre (t.trans b.tall)).mpr
    (g.symm.trans (b.col.inv u _ m)))⟩

theorem Setup.matching (b : Setup δ S v z₀ N T D) (e : SameDiff δ S x y p q)
    (r : SameDiff δ S x y i j) (d : q ≠ j) :
    MeetBy δ (D+v.length) x q ∨ MeetBy δ (D+v.length) x j := by
  have m := e.trans r b.sep
  have eq : p ≠ i := fun h ↦ d ((m.rect.right.cancel b.sep h).symm)
  obtain ⟨u,l,p₀,q₀,s⟩ := b.split m eq
  have c : (u++v).length ≤ D+v.length := by rw [List.length_append];omega
  have pq := (b.col.inv u _ p₀).trans (b.col.inv u _ q₀).symm
  rcases two_outputs b.win m (e.swap b.sep) pq s with h|h
  · exact Or.inl ⟨_,c,h.trans pq⟩
  exact Or.inr ⟨_,c,h.trans (m.together b.sep pq)⟩

theorem Setup.no_close (b : Setup δ S v z₀ N T D)
    (a : Panel (Seen δ S T) x p y q) (l : L + (Fintype.card Q - 1) ≤ T) :
    ¬ MeetBy δ L x p := by
  rintro ⟨w,c,d⟩
  obtain ⟨t,_,m,_⟩ := b.sep a.distinct.xp
  have ne : S.Nonempty := ⟨_,Cerny149.mem_inv.mp m⟩
  obtain ⟨k,r,g⟩ := cover b.win_sc ne (run δ w x)
  have s : Seen δ S T (inv δ S (w++k)) := ⟨_,by rw [List.length_append]; omega,rfl⟩
  exact a.apart s (by rwa [inv_cat,Cerny149.mem_inv])
    (by rwa [inv_cat,Cerny149.mem_inv,← d])

#print axioms Setup.matching

end Cerny151
