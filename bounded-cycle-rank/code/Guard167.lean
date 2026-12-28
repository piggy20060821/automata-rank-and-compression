/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Reach105

/-!
# Repeated returns to a fixed suffix and a common nearly stable image
-/

@[expose] public section

noncomputable section

namespace Cerny167

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}

/-- Each block is an actual word ending at the specified suffix. -/
inductive Guard (p : List A) (B : ℕ) : ℕ → List A → Prop
  | nil : Guard p B 0 []
  | step {k : ℕ} {w a : List A} : Guard p B k w → (a ++ p).length ≤ B →
      Guard p B (k+1) (w ++ (a ++ p))

theorem Guard.single (z : (u ++ p).length ≤ B) : Guard p B 1 (u ++ p) :=
  Guard.step .nil z

theorem Guard.bare (z : p.length ≤ B) : Guard p B 1 p :=
  Guard.single (u:=[]) z

theorem Guard.cat (a : Guard p B i u) (b : Guard p B j v) :
    Guard p B (i+j) (u ++ v) := by
  induction b with
  | nil => simpa using a
  | @step k w z _ s ih =>
    rw [← List.append_assoc]
    exact Guard.step ih s

theorem Guard.price (a : Guard p B k w) : w.length ≤ k*B := by
  induction a with
  | nil => simp
  | step _ s ih =>
    rw [List.length_append,Nat.succ_mul]
    exact Nat.add_le_add ih s

theorem Guard.ends (δ : A → Q → Q) (a : Guard p B k w) (pos : 0 < k) :
    out δ w ⊆ out δ p := by
  cases a with
  | nil => omega
  | step =>
    rw [← List.append_assoc,out_append]
    exact go_sub ..

/-- Doubling the available block budget and spending s further blocks. -/
def width (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | a+1 => width s a + s + width s a

/-- Every short return to the image costs at most e lost labels in all. -/
def Stable (δ : A → Q → Q) (p : List A) (B s e : ℕ) (v : List A) : Prop :=
  ∀ ⦃i w⦄, i ≤ s → Guard p B i w →
    (out δ v).card ≤ (out δ (v ++ w ++ v)).card + e

private theorem plateau_step (δ : A → Q → Q) (s e : ℕ) (cost : p.length ≤ B) (a : ℕ) :
    (∃ k v, 0 < k ∧ k ≤ width s a ∧ Guard p B k v ∧ Stable δ p B s e v) ∨
    (∃ k v, 0 < k ∧ k ≤ width s a ∧ Guard p B k v ∧
      (out δ v).card + a*(e+1) ≤ Fintype.card Q) := by
  induction a with
  | zero =>
    right
    exact ⟨1,p,by omega,le_rfl,Guard.bare cost,by simpa using card_le_univ (out δ p)⟩
  | succ a ih =>
    have inc : width s a ≤ width s (a+1) := by rw [width]; omega
    rcases ih with ⟨k,v,x,y,c,g⟩|⟨k,v,x,y,c,g⟩
    · exact Or.inl ⟨k,v,x,y.trans inc,c,g⟩
    by_cases r : Stable δ p B s e v
    · exact Or.inl ⟨k,v,x,y.trans inc,c,r⟩
    unfold Stable at r
    push Not at r
    obtain ⟨i,w,ic,gw,bad⟩ := r
    right
    refine ⟨k+i+k,v ++ w ++ v,by omega,by rw [width]; omega,(c.cat gw).cat c,?_⟩
    rw [Nat.succ_mul]
    omega

theorem plateau (δ : A → Q → Q) (cost : p.length ≤ B) (enough : Fintype.card Q < a*(e+1))
    (s : ℕ) :
    ∃ k v, 0 < k ∧ k ≤ width s a ∧ Guard p B k v ∧ Stable δ p B s e v := by
  rcases plateau_step δ s e cost a with g|⟨k,v,x,y,c,g⟩
  · exact g
  · omega

#print axioms plateau

end Cerny167
