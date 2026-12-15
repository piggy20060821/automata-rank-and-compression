/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Physical104
public import Augmentation104
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases

/-!
# A two-letter family on every odd number of states at least five
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset
open scoped Fin.NatCast

namespace OddTable

abbrev Q (d : ℕ) := Option (Fin d × Bool)

variable {d : ℕ} [NeZero d]

def point (i : Fin d) (c : Fin 3) : Q d :=
  if c = 0 then none else some (i,decide (c = 2))

def tag (i : Fin d) : Q d → Fin 3
  | none => 0
  | some (j,c) => if j = i then (if c then 2 else 1) else 0

def rot (s : Fin d) : Q d → Q d
  | none => none
  | some (j,c) => some (j+s,c)

def fold (x : Q d) := point (1 : Fin d) (tag 0 x+1)

def δ (d : ℕ) [NeZero d] : Bool → Q d → Q d
  | false => rot 1
  | true => fold

theorem size (d : ℕ) : Fintype.card (Q d) = 2*d+1 := by
  simp [Q,Nat.mul_comm]

theorem one_ne (hd : 2 ≤ d) : (1 : Fin d) ≠ 0 := by
  intro eq
  have v := congrArg Fin.val eq
  change 1 % d = 0 at v
  rw [Nat.mod_eq_of_lt hd] at v
  omega

@[simp] theorem rot_zero (x : Q d) : rot 0 x = x := by
  rcases x with _|⟨i,c⟩ <;> simp [rot]

theorem rot_add (i j : Fin d) (x : Q d) :
    rot j (rot i x) = rot (i+j) x := by
  rcases x with _|⟨k,c⟩ <;> simp [rot,add_assoc]

theorem rot_inj (i : Fin d) : Function.Injective (rot i) := by
  intro x y e
  have z := congrArg (rot (-i)) e
  simpa only [rot_add,add_neg_cancel,rot_zero] using z

theorem rot_word (n : ℕ) (x : Q d) :
    run (δ d) (List.replicate n false) x = rot (n : Fin d) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,run_cons,ih]
    change rot (n : Fin d) (rot 1 x) = rot _ x
    rw [rot_add,Nat.cast_succ,add_comm (1 : Fin d)]

theorem rot_reach (s : Fin d) (x : Q d) :
    run (δ d) (List.replicate s.val false) x = rot s x := by
  rw [rot_word,← Fin.ofNat_eq_cast,Fin.ofNat_val_eq_self]

omit [NeZero d] in
theorem point_tag (i : Fin d) (c : Fin 3) : tag i (point i c) = c := by
  fin_cases c <;> simp [point,tag]

omit [NeZero d] in
theorem point_inj (i : Fin d) : Function.Injective (point i) := by
  intro x y e
  have q := congrArg (tag i) e
  rwa [point_tag,point_tag] at q

theorem point_move (i j : Fin d) (c : Fin 3) :
    rot (j-i) (point i c) = point j c := by
  fin_cases c <;> simp [rot,point]

omit [NeZero d] in
theorem off_tag {i j : Fin d} (ne : i ≠ j) (c : Fin 3) :
    tag i (point j c) = 0 := by
  fin_cases c <;> simp [point,tag,ne.symm]

omit [NeZero d] in
theorem tags_separate {x y : Q d} (same : ∀ i, tag i x = tag i y) : x = y := by
  rcases x with _|⟨i,b⟩ <;> rcases y with _|⟨j,c⟩
  · rfl
  · have t := same j
    cases c <;> simp [tag] at t
  · have t := same i
    cases b <;> simp [tag] at t
  have t := same i
  by_cases eq : j = i
  · subst j
    cases b <;> cases c <;> simp_all [tag]
  cases b <;> simp [tag,eq] at t

theorem fold_focus (i : Fin d) (x : Q d) :
    fold (rot (-i) x) = point (1 : Fin d) (tag i x+1) := by
  rcases x with _|⟨j,b⟩
  · rfl
  simp [fold,rot,tag,← sub_eq_add_neg,sub_eq_zero]

theorem reset (hd : 2 ≤ d) (x : Q d) :
    run (δ d) [true,true] x = point (1 : Fin d) 1 := by
  change point (1 : Fin d) (tag 0 (point 1 (tag 0 x+1))+1) = _
  rw [off_tag (one_ne hd).symm,zero_add]

theorem rank_a (d : ℕ) [NeZero d] : rk (δ d) [false] = 2*d+1 := by
  change (univ.image (rot (1 : Fin d))).card = _
  rw [card_image_of_injective _ (rot_inj _),card_univ,size]

theorem rank_b (d : ℕ) [NeZero d] : rk (δ d) [true] = 3 := by
  have same : univ.image (fold (d := d)) = univ.image (point (1 : Fin d)) := by
    ext y
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    rintro ⟨c,rfl⟩
    refine ⟨point 0 (c-1),?_⟩
    rw [fold,point_tag,sub_add_cancel]
  change (univ.image (fold (d := d))).card = 3
  rw [same,card_image_of_injective _ (point_inj _),card_univ,Fintype.card_fin]

end OddTable

end Cerny104
