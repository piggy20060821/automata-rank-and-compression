/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Colours117

/-!
# Count shared and disjoint endpoint collisions with their actual multiplicities
-/

@[expose] public section

noncomputable section

namespace Cerny117

open Finset Cerny114

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {Y F S U V T X : Finset Q}
    {I J : Finset ℕ} {x y : Q} {i j t s h z p a k d m n D : ℕ}
    {E : ℕ → Finset Q} {N : ℕ → Q → Finset Q}
    {K : ℕ → ℕ} {C : ℕ → Finset Q}
    {L R : ℕ → Q}

abbrev Paint (Q : Type*) (d : ℕ) := (Q → Fin d) × (Q → Fin d)

def tag (L R : ℕ → Q) (g : Paint Q d) (i : ℕ) :=
  (g.1 (L i),g.2 (R i))

def bins (J : Finset ℕ) (L R : ℕ → Q) (g : Paint Q d) (i : ℕ) :=
  J.filter (fun j ↦ tag L R g i = tag L R g j)

def cell (V : Finset Q) (g : Q → Fin d) (x : Q) :=
  V.filter (fun y ↦ g x = g y)

theorem cell_sum (V : Finset Q) (x : Q) (w : Q → ℕ) (d : ℕ) :
    d * (∑ f : Q → Fin d, ∑ y ∈ cell V f x, w y) ≤
      Fintype.card (Q → Fin d) * ((∑ y ∈ V, w y) + d * w x) := by
  have eq (f : Q → Fin d) :
      (∑ y ∈ cell V f x, w y) = ∑ y ∈ V, hit f x y * w y := by
    simp [cell,hit,sum_filter,ite_mul]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply le_trans (b:=∑ y ∈ V,
    Fintype.card (Q → Fin d) * (w y + (if y=x then d*w x else 0)))
  · apply sum_le_sum
    intro y _
    rw [← sum_mul,← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ (hit_le d x y))
    by_cases h : y=x
    · rw [h,ite_eq_left rfl,ite_eq_left rfl]
      exact le_of_eq (by ring)
    simp [h]
  rw [← mul_sum,sum_add_distrib]
  apply Nat.mul_le_mul_left
  simp
  split <;> omega

theorem pair_sum (x y u v : Q) (diff : ¬(x=u ∧ y=v)) (d : ℕ) :
    d*d * (∑ f : Paint Q d,
      if (f.1 x,f.2 y) = (f.1 u,f.2 v) then 1 else (0:ℕ)) ≤
    Fintype.card (Paint Q d) * (1 + (if u=x then d else 0) + (if v=y then d else 0)) := by
  have eq (f : Paint Q d) :
      (if (f.1 x,f.2 y) = (f.1 u,f.2 v) then 1 else (0:ℕ)) =
        hit f.1 x u * hit f.2 y v := by
    by_cases a : f.1 x = f.1 u <;> by_cases b : f.2 y = f.2 v <;> simp [hit,a,b]
  simp_rw [eq]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul]
  rw [show d*d*((∑ f : Q → Fin d, hit f x u)*(∑ f : Q → Fin d, hit f y v)) =
    (d*(∑ f : Q → Fin d, hit f x u))*(d*(∑ f : Q → Fin d, hit f y v)) by ring]
  apply le_trans (Nat.mul_le_mul (hit_le d x u) (hit_le d y v))
  rw [Fintype.card_prod]
  by_cases c : u=x
  · have b : v≠y := fun e ↦ diff ⟨c.symm,e.symm⟩
    simp only [ite_eq_right b]
    exact le_of_eq (by ring)
  simp only [ite_eq_right c]
  exact le_of_eq (by ring)

theorem bins_sum (diff : ∀ j ∈ J, ¬(L i=L j ∧ R i=R j)) (d : ℕ) :
    d*d * (∑ g : Paint Q d, (bins J L R g i).card) ≤
      Fintype.card (Paint Q d) * (J.card +
        d*(J.filter (fun j ↦ L j = L i)).card + d*(J.filter (fun j ↦ R j = R i)).card) := by
  have eq (g : Paint Q d) :
      (bins J L R g i).card = ∑ j ∈ J, if tag L R g i = tag L R g j then 1 else (0:ℕ) := by
    simp [bins]
  simp_rw [eq]
  rw [sum_comm,mul_sum]
  apply le_trans (b:= ∑ j ∈ J, Fintype.card (Paint Q d) *
    (1 + (if L j = L i then d else 0) + if R j = R i then d else 0))
  · exact sum_le_sum fun j mj ↦ pair_sum _ _ _ _ (diff j mj) d
  rw [← mul_sum,sum_add_distrib,sum_add_distrib]
  simp [← sum_filter,mul_comm]

end Cerny117
