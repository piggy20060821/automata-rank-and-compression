/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Counting146

/-!
# Using the first image loss and a first new compulsory output
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

def allowance (n : ℕ) := tri n - min 2 (n-1)

theorem tri_expand (m n : ℕ) : tri (m+n) = tri m + tri n + m*n := by
  have e := tri_twice (m+n)
  have f := tri_twice m
  have g := tri_twice n
  nlinarith

theorem carry (m n : ℕ) (hn : 0 < n) :
    tri m + allowance n ≤ allowance (m+n) := by
  have z : m ≤ m*n := Nat.le_mul_of_pos_right _ hn
  have u : n ≤ tri n := by
    cases n with
    | zero => omega
    | succ k => rw [tri]; omega
  rw [allowance,allowance,tri_expand]
  omega

theorem allowance_mono (mn : m ≤ n) : allowance m ≤ allowance n := by
  by_cases e : m=0
  · subst m
    simp [allowance,tri]
  have h := carry (n-m) m (by omega)
  rw [Nat.sub_add_cancel mn] at h
  omega

theorem first (possible : CanMiss δ P) : Front δ (Fintype.card Q - 1) 1 := by
  by_contra bad
  have eq (a : A) : out δ [a] = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    by_contra! h
    exact bad ⟨[a],le_rfl,by omega⟩
  have all (v : List A) : out δ v = univ := by
    induction v with
    | nil => simp [out]
    | cons a v ih =>
      change out δ ([a]++v) = univ
      rw [out_append,eq]
      exact ih
  obtain ⟨w,m⟩ := possible
  exact m ((all w).symm ▸ subset_univ _)

theorem start (root : Root δ P) (hi : 2 ≤ size P) : Back δ P (P.card+1) 1 := by
  have e : (out δ []).card = Fintype.card Q := by simp [out]
  unfold size at hi
  obtain ⟨w,D,h,m⟩ := (Guard.start δ P).expand (j:=1) root (by omega) (by omega)
  exact ⟨w,D,h,m⟩

theorem both_fine (root : Root δ P) (ri : Inward δ P) (possible : CanMiss δ P) :
    Miss δ P (allowance (size P)) := by
  by_cases low : size P ≤ 1
  · rw [allowance,Nat.sub_eq_zero_of_le low,min_eq_right (by omega),Nat.sub_zero]
    exact both root ri possible
  have b := start root (by omega)
  have v := first possible
  by_cases eq : size P = 2
  · have u : P.card+1 = Fintype.card Q := by unfold size at eq; omega
    obtain ⟨w,D,h,f⟩ := b
    obtain ⟨a,l,p⟩ := v
    have g : (out δ (a++w)).card ≤ (out δ a).card := by rw [out_append]; exact go_le ..
    apply (h.use a (fun e ↦ by have := card_le_card e; omega)).mono
    rw [eq]
    exact le_trans (Nat.add_le_add_right l 1) (by decide)
  have room : P.card+2 ≤ Fintype.card Q := by unfold size at low eq; omega
  have ea : (Fintype.card Q - P.card - 2) + 3 = size P := by unfold size at *; omega
  rw [allowance,min_eq_left (show 2 ≤ size P-1 by omega)]
  apply race root ri possible (Fintype.card Q - P.card - 2)
    (j:=3) (k:=P.card+1) (t:=1) _ b
  · omega
  · omega
  · rw [show tri 3 = 6 by decide]
    omega
  rw [show P.card+1+(Fintype.card Q-P.card-2) = Fintype.card Q-1 by omega]
  exact v

#print axioms both_fine

end Cerny146
