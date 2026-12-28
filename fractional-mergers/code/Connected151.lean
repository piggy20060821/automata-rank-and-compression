/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Through151

/-!
# Passing the two-omission bound through arbitrary quotients
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q I : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    {δ : A → Q → Q} {τ : A → I → I} {π : Q → I} {x y : Q}
    {u v w : List A} {a : A} {n m k h d H L B J K D T G N U V M j s t r : ℕ}


def orderBound (s : ℕ) := 16*s*s*(level (2*s)+4*s+2)

theorem order_low (ps : 1 ≤ s) (h : orderBound s ≤ n) :
    level (2*s) ≤ n/(16*s*s) ∧ 4*s ≤ n/(16*s*s) ∧ 4*s*(2*(4*s)) ≤ n := by
  have d : 0 < 16*s*s := by positivity
  have l : level (2*s)+4*s+2 ≤ n/(16*s*s) :=
    (Nat.le_div_iff_mul_le d).mpr (by rw [Nat.mul_comm]; exact h)
  have b : 4*s*(2*(4*s)) ≤ orderBound s := by
    rw [show 4*s*(2*(4*s))=16*s*s*2 by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨by omega,by omega,b.trans h⟩

theorem Factor.pay (p : Factor δ τ π) (ps : 1 ≤ s) (sc : TransitiveAction δ)
    (two : Loss δ 2) (h : orderBound s ≤ Fintype.card Q)
    (big : Fintype.card Q/(16*s*s) ≤ Fintype.card I)
    (small : Cerny147.SmallQuotients τ (Fintype.card Q/(16*s*s))) :
    ∃ w : List A, 2*s*w.length ≤ Fintype.card Q^3 ∧ Bottom τ w := by
  let n := Fintype.card Q
  let b := Fintype.card I
  have le : b ≤ n := Fintype.card_le_of_surjective _ p.onto
  obtain ⟨v,m⟩ := bottom_exists τ
  by_cases sm : 2*s*b ≤ n
  · obtain ⟨w,c,l⟩ := cubic τ v
    refine ⟨w,?_,fun u ↦ l.trans (m u)⟩
    calc
      _ ≤ 2*s*b^3 := Nat.mul_le_mul_left _ c
      _ = (2*s*b)*b^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul sm (Nat.pow_le_pow_left le _)
      _ = _ := (pow_succ' n 2).symm
  have cp : n/(16*s*s) ≤ b/(2*(2*(2*s))) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*(2*(2*s)))).mpr
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*s)
    rw [show 2*s*(n/(16*s*s)*(2*(2*(2*s)))) = 16*s*s*(n/(16*s*s)) by ring]
    exact (Nat.mul_div_le ..).trans (by omega)
  have h' : Cerny147.SmallQuotients τ (b/(2*(2*(2*s)))) :=
    fun R c a Y k ↦ (small R c a Y k).trans cp
  obtain ⟨w,c,l⟩ := small_rank (p.loss two) h' (p.connected sc)
    (by omega : 1 ≤ 2*s) ((order_low ps h).1.trans big) v
  exact ⟨w,c.trans (Nat.pow_le_pow_left le _),fun u ↦ l.trans (m u)⟩

theorem connected (two : Loss δ 2) (sc : TransitiveAction δ) (ps : 1 ≤ s)
    (h : orderBound s ≤ Fintype.card Q) (v : List A) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧
       (out δ w).card ≤ (out δ v).card := by
  classical
  obtain ⟨I,inst,τ,π,p,big,small⟩ :=
    factor_min δ (Nat.div_le_self (Fintype.card Q) (16*s*s))
  obtain ⟨_,z,l⟩ := order_low ps h
  exact p.through ps (p.cap two sc (z.trans big) l) (p.pay ps sc two h big small) v

#print axioms connected

end Cerny151
