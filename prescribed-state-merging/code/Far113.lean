/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pieces113

/-!
# Counting the remaining distant pairs in the ordered cover
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

/-- At most one direction can be counted for points in different
pieces. In either direction, a counted point must be distant. -/
theorem pair_count (T N : Q → Finset Q) (g : Q → Q)
    (ord : ∀ x y, y ∈ T x → x ∈ T y → g x = g y)
    (sym : ∀ x y, y ∈ N x → x ∈ N y)
    (no : ∀ x y, y ∈ T x → y ∉ N x) :
    2*(∑ x, (T x).card) + ∑ x, (N x).card ≤
      Fintype.card Q * Fintype.card Q + squares g := by
  have step (x y : Q) :
      ((if y ∈ T x then 1 else 0) + (if x ∈ T y then 1 else 0) +
        (if y ∈ N x then 1 else 0) : ℕ) ≤ 1 + (if g x = g y then 1 else 0) := by
    by_cases c : y ∈ N x
    · have i : y ∉ T x := fun k ↦ no x y k c
      have j : x ∉ T y := fun k ↦ no y x k (sym x y c)
      simp [c,i,j]
    by_cases a : y ∈ T x
    · by_cases b : x ∈ T y
      · simp [c,a,b,ord x y a b]
      simp [c,a,b]
    by_cases b : x ∈ T y <;> simp [c,a,b]
  have u := sum_le_sum (s:=univ) (fun x _ ↦ sum_le_sum (s:=univ) (fun y _ ↦ step x y))
  have l (J : Q → Finset Q) (x : Q) :
      (∑ y, if y ∈ J x then 1 else (0:ℕ)) = (J x).card := by simp
  simp only [sum_add_distrib] at u
  have flip : (∑ x, ∑ y, if x ∈ T y then 1 else (0:ℕ)) = ∑ y, (T y).card := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ l T x
  rw [flip,same_square] at u
  simp_rw [l T,l N,sum_const,card_univ,smul_eq_mul,mul_one] at u
  rw [two_mul]
  exact u

theorem far_budget (G : ∀ i, piece g i ⊆ I i)
    (ord : ∀ x y, y ∈ I (g x) → x ∈ I (g y) → g x = g y)
    (sparse : ∀ i, ∀ x ∈ I i, r ≤ (I i \ near δ univ h x).card + (e+1))
    (sm : ∀ i, (I i).card ≤ r)
    (many : Fintype.card Q + 2*h ≤ volume δ h) (k : ℕ) :
    2*reserve g k r r + 2*h ≤ Fintype.card Q * Fintype.card Q +
      2*(e+k)*Fintype.card Q := by
  let T := fun x ↦ I (g x) \ near δ univ h x
  have v : 2*(∑ x, (T x).card) + volume δ h ≤
      Fintype.card Q * Fintype.card Q + squares g :=
    pair_count T (near δ univ h) g
      (fun x y a b ↦ ord x y (mem_sdiff.mp a).1 (mem_sdiff.mp b).1)
      (fun _ _ a ↦ mem_near.mpr ⟨mem_univ _,(mem_near.mp a).2.swap⟩)
      (fun _ _ a ↦ (mem_sdiff.mp a).2)
  have l : (∑ _ : Q, r) ≤ ∑ x, ((T x).card + (e+1)) :=
    sum_le_sum fun x _ ↦ sparse _ _ (G (g x) (mem_piece.mpr rfl))
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_const,card_univ,smul_eq_mul] at l
  have s := total_price (k:=k) (g:=g) (r:=r) (fun i ↦ (card_le_card (G i)).trans (sm i))
  linarith only [s,v,l,many]

theorem retire_far (sc : TransitiveAction δ)
    (safe : Alone δ p (Fintype.card Q-1+w.length+h))
    (floor : ∀ u : List A, u.length ≤ Fintype.card Q-1 →
      r ≤ (out δ (u++w)).card+e) (mx : x ∈ out δ w) :
    r ≤ (out δ w \ near δ univ h x).card + (e+1) := by
  obtain ⟨u,d,_,_,c⟩ := profit sc safe mx
  have a := floor u d
  have b := card_sdiff_add_card_eq_card (near_sub δ (out δ w) h x)
  have eq : out δ w \ near δ univ h x = out δ w \ near δ (out δ w) h x := by
    ext y
    simp only [mem_sdiff,mem_near,mem_univ,true_and]
    tauto
  rw [eq]
  omega

#print axioms far_budget

end Cerny113

