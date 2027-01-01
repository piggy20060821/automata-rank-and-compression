/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideCycle206

/-!
# Exact physical reset threshold in the extremal binary case
-/

@[expose] public section

namespace Cerny206.Wide

open Cerny104 Cerny202.Pressure Finset

variable {Q : Type*} {δ : Bool → Q → Q} {s : Bool}

/-- Reset measured by the literal word action. -/
def Resets (δ : Bool → Q → Q) (w : List Bool) : Prop := ∀ x y, run δ w x = run δ w y

/-- The actual reset threshold. -/
def Threshold (δ : Bool → Q → Q) (k : ℕ) : Prop :=
  (∃ w : List Bool, w.length = k ∧ Resets δ w) ∧ ∀ v, Resets δ v → k ≤ v.length

namespace Polygon

variable (P : Polygon δ s) {i l : ℕ} {w : List Bool}

/-- Track a single labeled starting point. Here k is the number of times the
trajectory itself traversed the fold, and m counts full laps. -/
theorem counter (w : List Bool) (hi : i ≤ P.t) :
    ∃ j k m, j ≤ P.t ∧ run δ w (P.p i) = P.p j ∧
      i + w.count s + k = j + (P.t+1)*m ∧ j + (P.t+1)*k ≤ i+w.length := by
  induction w generalizing i with
  | nil => exact ⟨i,0,0,hi,rfl,by simp,by simp⟩
  | cons a w ih =>
    rw [run_cons,List.count_cons,List.length_cons]
    by_cases e : a = s
    · subst a
      simp only [beq_self_eq_true,ite_true]
      rcases hi.eq_or_lt with eq|lt
      · subst i
        rw [P.wrap]
        obtain ⟨j,k,m,hj,r,b,c⟩ := ih (Nat.zero_le _)
        exact ⟨j,k,m+1,hj,r,by rw [Nat.mul_succ]; omega,by omega⟩
      rw [P.rot _ lt]
      obtain ⟨j,k,m,hj,r,b,c⟩ := ih lt
      exact ⟨j,k,m,hj,r,by omega,by omega⟩
    have no : ¬ (a == s) = true := fun l ↦ e (eq_of_beq l)
    rw [ite_eq_right no,Bool.eq_not_of_ne e]
    rcases hi.eq_or_lt with eq|lt
    · subst i
      rw [P.fold]
      obtain ⟨j,k,m,hj,r,b,c⟩ := ih (Nat.zero_le _)
      exact ⟨j,k+1,m+1,hj,r,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega⟩
    rw [P.keep _ lt]
    obtain ⟨j,k,m,hj,r,b,c⟩ := ih hi
    exact ⟨j,k,m,hj,r,by omega,by omega⟩

omit P in
theorem residue (n x a b c : ℕ) (e : x + c = a + n*b) :
    x + c ≡ a [MOD n] := by
  unfold Nat.ModEq
  rw [e,Nat.add_mul_mod_self_left]

/-- If outputs agree then the extra traversals started from different residues. -/
theorem price (eq : run δ w (P.p i) = run δ w (P.p l))
    {k j m k' j' m' : ℕ} (xj : j ≤ P.t) (yj : j' ≤ P.t)
    (out : run δ w (P.p i) = P.p j) (out' : run δ w (P.p l) = P.p j')
    (first : i + w.count s + k = j + (P.t+1)*m)
    (second : l + w.count s + k' = j' + (P.t+1)*m') :
    i+k ≡ l+k' [MOD P.t+1] := by
  have e := P.inj _ _ xj yj (out.symm.trans (eq.trans out'))
  subst j'
  have h1 : (i+k)+w.count s ≡ j [MOD P.t+1] :=
    residue _ _ _ m _ (by omega)
  have h2 : (l+k')+w.count s ≡ j [MOD P.t+1] :=
    residue _ _ _ m' _ (by omega)
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h1.trans h2.symm)

theorem lower (res : Resets δ w) : P.t^2 ≤ w.length := by
  by_contra! short
  rw [pow_two] at short
  choose j k m hj out score l using
    (fun i : Fin (P.t+1) ↦ P.counter w (Nat.le_of_lt_succ i.isLt))
  have small (i : Fin (P.t+1)) : k i < P.t := by
    by_contra! big
    have g := Nat.mul_le_mul_left (P.t+1) big
    rw [Nat.add_mul,Nat.one_mul] at g
    have a := l i
    have b := i.isLt
    omega
  let f (i : Fin (P.t+1)) : Fin P.t := ⟨k i,small i⟩
  have inj : Function.Injective f := by
    intro a b h
    have ek : k a = k b := congrArg Fin.val h
    have r := P.price (i := a.val) (l := b.val) (w := w) (res _ _)
      (hj a) (hj b) (out a) (out b) (score a) (score b)
    rw [ek] at r
    exact Fin.ext ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) r).eq_of_lt_of_lt
      a.isLt b.isLt)
  have size := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin] at size
  omega

include P in
theorem exact [Fintype Q] (pos : 2 ≤ Fintype.card Q) :
    Threshold δ ((Fintype.card Q - 1)^2) := by
  rw [P.card] at pos ⊢
  rw [Nat.add_sub_cancel]
  exact ⟨⟨_,P.reset_len (by omega),fun x y ↦ (P.reset x).trans (P.reset y).symm⟩,
    fun _ ↦ P.lower⟩

end Polygon

/-- A physical pair requiring the full binomial budget forces the exact square
reset threshold on every binary automaton with at least five states. -/
theorem binary_exact [Fintype Q] {x y : Q} (n : 5 ≤ Fintype.card Q)
    (h : ExactPair δ x y ((Fintype.card Q).choose 2)) :
    Threshold δ ((Fintype.card Q - 1)^2) := by
  obtain ⟨a,f⟩ := binary_classification n h
  obtain ⟨P⟩ := f.polygon
  exact P.exact (by omega)

#print axioms Polygon.counter
#print axioms Polygon.lower
#print axioms binary_exact

end Cerny206.Wide
