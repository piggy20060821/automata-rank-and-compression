/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MinFamily175

/-!
# Summing charges while allowing any jumps in defect
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

theorem pay (sc : TransitiveAction δ) (e : ExactOne (family δ z) C) (h : Reads δ C b f)
    (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧
       w.length ≤ k^2 + k*(b-1) := by
  induction k with
  | zero => exact ⟨[],Nat.zero_le _,by simp⟩
  | succ k ih =>
    obtain ⟨p,d,cp⟩ := ih (by omega)
    have ar : (k+1)^2 + (k+1)*(b-1) = k^2 + k*(b-1) + 2*k + max b 1 := by
      simp only [sq,add_mul,mul_add,mul_one,one_mul]
      omega
    rw [ar]
    by_cases adv : k+1 ≤ Fintype.card Q - (out δ p).card
    · exact ⟨p,adv,by omega⟩
    have eq : Fintype.card Q - (out δ p).card = k := by omega
    have sm : (out δ z).card < (out δ p).card := by omega
    obtain ⟨w,lw,loss⟩ := first_exit (closed δ z) e h (escapes sc e h sm)
    have cp' := card_le_univ (out δ p)
    refine ⟨p ++ w,by omega,?_⟩
    rw [List.length_append,add_assoc,add_assoc]
    rw [eq] at lw
    omega

theorem hit_min (sc : TransitiveAction δ) (least : Least δ z)
    (e : ExactOne (family δ z) C) (h : Reads δ C b f) :
    let d := Fintype.card Q - (out δ z).card
    ∃ w : List A, (out δ w).card = (out δ z).card ∧ w.length ≤ d^2 + d*(b-1) := by
  obtain ⟨w,drop,cost⟩ := pay sc e h le_rfl
  have u := card_le_univ (out δ w)
  have m := least w
  exact ⟨w,by omega,cost⟩

#print axioms pay
#print axioms hit_min

end Cerny175
