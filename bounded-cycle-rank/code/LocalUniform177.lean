/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import UniformReading177
public import Restrict110

/-!
# Removing strong connectivity on classes closed under restriction
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

open Cerny177.Short Cerny110

universe uA
variable {C : ClassTest.{uQ,uA}}

def Entire (C : ClassTest.{uQ,uA}) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    (δ : A → Q → Q) (z : List A), C Q A δ z → N ≤ Fintype.card Q →
      ∃ u, (out δ u).card ≤ (out δ z).card ∧ l*u.length < (Fintype.card Q)^3

def Restricted (C : ClassTest.{uQ,uA}) : Prop :=
  ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] (δ : A → Q → Q)
    (z : List A), C Q A δ z → ∀ (S : Finset Q) (cl : Closed δ S),
      C (↥S) A (localAction cl) z

theorem all_components (local_time : Uniform C) (sub : Restricted C) : Entire C := by
  intro l _
  let s := l+1
  have ps : 0 < s := Nat.succ_pos _
  obtain ⟨M,b⟩ := local_time s ps
  refine ⟨s*(M+1),?_⟩
  intro Q A _ _ δ v ok big
  let n := Fintype.card Q
  have sn : s ≤ n := (Nat.le_mul_of_pos_right s (Nat.succ_pos _)).trans big
  have pn : 0 < n := ps.trans_le sn
  have cost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · exact small_price cl small v
    have m : M+1 ≤ S.card := Nat.le_of_mul_le_mul_left (big.trans (le_of_not_ge small)) ps
    have hh : Nonempty (↥S) := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨⟨x,hx⟩⟩
    obtain ⟨u,hit,c⟩ := b (localAction cl) v (sub δ v ok S cl) (local_sc cl sc)
      (by rw [Fintype.card_coe];omega)
    rw [local_rank,local_rank] at hit
    rw [Fintype.card_coe,pow_succ',sq] at c
    exact ⟨u,c.le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (card_le_univ _) (card_le_univ _))),hit⟩
  obtain ⟨u,c,hit⟩ := combine (Nat.mul_le_mul_right n sn) cost
    (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at c
  refine ⟨u,hit,?_⟩
  change (l+1)*u.length ≤ n*(n*n) at c
  change l*u.length < n^3
  rw [pow_succ',sq]
  rcases Nat.eq_zero_or_pos u.length with h|h
  · rw [h,mul_zero]
    exact Nat.mul_pos pn (Nat.mul_pos pn pn)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self l) h).trans_le c

/-- At most K states are outside the cycles of this letter. -/
def Small (δ : A → Q → Q) (K : ℕ) (b : A) :=
  ∃ D : Finset Q, D.card ≤ K ∧ ∀ x ∉ D, ∃ d : ℕ, 0 < d ∧
    run δ (List.replicate d b) x = x

def ThinWord (K : ℕ) : ClassTest.{uQ,uA} := fun _ _ _ _ δ z ↦
  ∀ b ∈ z, Small δ K b

theorem restricted_thin (K : ℕ) : Restricted (ThinWord.{uQ,uA} K) := by
  intro Q A _ _ δ z ok S cl b hb
  obtain ⟨D,dk,hd⟩ := ok b hb
  let R := (univ : Finset (↥S)).filter fun x ↦ x.val ∈ D
  have inside : R.image Subtype.val ⊆ D := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp ht).2
  refine ⟨R,?_,?_⟩
  · rw [← card_image_of_injective R Subtype.val_injective]
    exact (card_le_card inside).trans dk
  intro x hx
  obtain ⟨d,pd,h⟩ := hd x.val (fun present ↦ hx (mem_filter.mpr ⟨mem_univ _,present⟩))
  exact ⟨d,pd,Subtype.ext ((local_run cl _ _).trans h)⟩

#print axioms all_components
#print axioms restricted_thin

end Quiet

end Cerny177
