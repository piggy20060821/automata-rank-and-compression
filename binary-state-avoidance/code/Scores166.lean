/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ratio166

/-!
# Reading the same list of candidates from opposite ends
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}
variable {w : Plan m V → ℕ}

def ticket (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) (x : Fin m) :=
  if reject σ l A x then 16 else 1

def weight (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :
    List (Fin m) → ℕ
  | [] => 1
  | x :: a => ticket σ l (a.toFinset ∪ A) x * weight σ l A a

theorem weight_snoc (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m))
    (a : List (Fin m)) (x : Fin m) :
    weight σ l A (a ++ [x]) = weight σ l (insert x A) a * ticket σ l A x := by
  induction a with
  | nil => simp [weight]
  | cons y a ih =>
    rw [List.cons_append,weight,weight,ih,Nat.mul_assoc]
    have h : (a ++ [x]).toFinset ∪ A = a.toFinset ∪ insert x A := by
      ext; simp
    rw [h]

theorem weight_eq (e : agrees σ τ l (a.toFinset ∪ A)) :
    weight τ l A a = weight σ l A a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have sub : a.toFinset ∪ A ⊆ (x::a).toFinset ∪ A := by
      intro i; simp only [mem_union,List.mem_toFinset,List.mem_cons];tauto
    have mx : x ∈ (x::a).toFinset ∪ A := by simp
    rw [weight,weight,ih (e.sub sub),ticket,ticket,e.reject_eq sub mx]

def mass (l : List (Step m)) (a : List (Fin m)) (σ : Plan m V) := weight σ l ∅ a

theorem mass_visible (l : List (Step m)) (a : List (Fin m)) :
    visible (V:=V) (mass l a) l a.toFinset := by
  intro σ τ e
  exact weight_eq (A:=∅) (a:=a) (e.sub (by simp))

def wins (V : ℕ) (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) :=
  ∃ x ∈ A, x ≠ 0 ∧ Survives V σ.val A l x

theorem both (a : List (Fin m))
    (bad : ¬wins V σ l (insert 0 (a.toFinset ∪ A ∪ B))) :
    16^a.length ≤ weight σ l A a * weight σ l B a.reverse := by
  induction a generalizing B with
  | nil => simp [weight]
  | cons x a ih =>
    have h : reject σ l (a.toFinset ∪ A) x ∨ reject σ l B x := by
      by_contra! no
      obtain ⟨ne,v⟩ := keep no.1 no.2
      apply bad
      rw [show (x::a).toFinset ∪ A ∪ B = insert x (a.toFinset ∪ A ∪ B) by
        ext; simp]
      exact ⟨x,by simp,ne,v⟩
    have low : 16 ≤ ticket σ l (a.toFinset ∪ A) x * ticket σ l B x := by
      unfold ticket
      split <;> split <;> first | decide | tauto
    have e : (x::a).toFinset ∪ A ∪ B = a.toFinset ∪ A ∪ insert x B := by
      ext; simp
    rw [e] at bad
    rw [List.reverse_cons,weight_snoc,weight,List.length_cons,pow_succ]
    apply (Nat.mul_le_mul (ih bad) low).trans
    exact le_of_eq (by ring)

theorem reversible (bad : ¬wins V σ l (insert 0 a.toFinset)) :
    4^a.length ≤ mass l a σ + mass l a.reverse σ := by
  have r : 16^a.length ≤ mass l a σ * mass l a.reverse σ := by
    apply both (A:=∅) (B:=∅)
    simpa using bad
  rw [show 16 = (4:ℕ)*4 by decide,mul_pow] at r
  by_contra! h
  exact (not_lt.mpr r) (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega))

#print axioms reversible

end Cerny166
