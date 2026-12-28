/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Selector193
public import Copies150
public import Prepend192

/-!
# Cost of removing a small cell without requiring a fastest choice
-/

@[expose] public section

noncomputable section

namespace Cerny193

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Activity

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t s g d r H M N G B J₀ T₀ : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two Cerny149 Cerny150
variable {I J : Type*} [Fintype I] [Fintype J]

open Cerny192.Many

def ShrinkBudget (δ : A → Q → Q) (r s b : ℕ) : Prop :=
  ∀ F : Finset Q, 0 < F.card → F.card ≤ s → r * F.card < Fintype.card Q →
    ∃ u : List A, s^3*u.length ≤ b*(Fintype.card Q)^2*F.card^2 ∧
      (inv δ F u).card < F.card

theorem ShrinkBudget.erase (h : ShrinkBudget δ r s b) (S : Finset Q)
    (sm : S.card ≤ s) (light : r*S.card < Fintype.card Q) :
    ∃ u : List A, s^3*u.length ≤ b*(Fintype.card Q)^2*S.card^3 ∧ inv δ S u = ∅ := by
  induction num : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases zero : S.card = 0
    · exact ⟨[],by simp,by rw [inv_nil]; exact card_eq_zero.mp zero⟩
    obtain ⟨u,cost,lt⟩ := h S (Nat.pos_of_ne_zero zero) sm light
    obtain ⟨v,price,avoid⟩ := ih _ (lt.trans_eq num) (inv δ S u) (lt.le.trans sm)
      ((Nat.mul_le_mul_left r lt.le).trans_lt light) rfl
    refine ⟨v++u,?_,by rw [inv_cat,avoid]⟩
    rw [List.length_append,Nat.mul_add,← num]
    apply (Nat.add_le_add price cost).trans
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ S.card^2*(inv δ S u).card + S.card^2 := by
        rw [pow_succ]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lt.le 2)) _
      _ = S.card^2*((inv δ S u).card+1) := (Nat.mul_succ ..).symm
      _ ≤ S.card^2*S.card := Nat.mul_le_mul_left _ lt
      _ = _ := (pow_succ _ 2).symm

theorem least_count (δ : A → Q → Q) (p : List A) (pos : 0 < (out δ p).card) :
    ∃ y ∈ out δ p, 0 < (inv δ {y} p).card ∧
      (out δ p).card*(inv δ {y} p).card ≤ Fintype.card Q := by
  obtain ⟨y,hy,least⟩ := exists_min_image (out δ p)
    (fun j ↦ (inv δ {j} p).card) (card_pos.mp pos)
  have full : inv δ (out δ p) p = univ := by
    ext i
    simp only [Cerny149.mem_inv,mem_univ,iff_true]
    exact mem_go.mpr ⟨i,mem_univ i,rfl⟩
  obtain ⟨i,_,e⟩ := mem_go.mp hy
  refine ⟨y,hy,card_pos.mpr ⟨i,Cerny149.mem_inv.mpr (mem_singleton.mpr e)⟩,?_⟩
  simpa only [sum_const,smul_eq_mul,inverse_size,full,card_univ] using
    (sum_le_sum (s:=out δ p) (f:=fun _ ↦ (inv δ {y} p).card)
      (g:=fun j ↦ (inv δ {j} p).card) least)

#print axioms ShrinkBudget.erase
#print axioms least_count

end Activity

end Cerny193
