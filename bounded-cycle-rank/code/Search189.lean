/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bad188

/-!
# A bounded family of tests stable under simultaneous motions
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}


/-- Every extension prepends one motion to every current test. -/
def shift (U L : Finset (List A)) : Finset (List A) :=
  (U ×ˢ L).image fun i ↦ i.1 ++ i.2

theorem shift_mem :
    w ∈ shift U L ↔ ∃ u ∈ U, ∃ v ∈ L, u ++ v = w := by
  simp [shift]
  grind

theorem shift_card (U L : Finset (List A)) :
    (shift U L).card ≤ U.card * L.card := card_image_le.trans (card_product ..).le

/-- A finite budget for a simultaneous family of motions. -/
def menu (B h : ℕ) (U : Finset (List A)) : Prop :=
  U.card ≤ h ∧ ∀ u ∈ U, u.length ≤ B

theorem search (F : Finset (List A) → ℕ) (cap : ∀ X, F X ≤ n)
    (enough : n < F L + (e + 1) * k) (B h : ℕ) {l : ℕ}
    (cost : ∀ v ∈ L, v.length ≤ l) :
    ∃ J : Finset (List A), L ⊆ J ∧ J.card ≤ (h+1)^k * L.card ∧
      (∀ v ∈ J, v.length ≤ l + k*B) ∧
      ∀ U, menu B h U → F (J ∪ shift U J) ≤ F J + e := by
  induction k generalizing L l with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at enough
    exact False.elim (not_lt.mpr (cap L) enough)
  | succ k ih =>
    by_cases done : ∀ U, menu B h U → F (L ∪ shift U L) ≤ F L + e
    · refine ⟨L,Subset.refl _,?_,fun v hv ↦ (cost v hv).trans (Nat.le_add_right ..),done⟩
      exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos h) _)
    push Not at done
    obtain ⟨U,ok,gain⟩ := done
    let W := L ∪ shift U L
    have en : n < F W + (e + 1) * k := by
      rw [Nat.mul_succ] at enough
      change F L + e < F W at gain
      omega
    have c : ∀ v ∈ W, v.length ≤ l+B := by
      intro v hv
      rcases mem_union.mp hv with a|a
      · exact (cost v a).trans (Nat.le_add_right ..)
      obtain ⟨u,hu,w,hw,rfl⟩ := shift_mem.mp a
      rw [List.length_append,Nat.add_comm]
      exact Nat.add_le_add (cost w hw) (ok.2 u hu)
    obtain ⟨J,sub,size,time,good⟩ := ih en c
    refine ⟨J,Subset.trans subset_union_left sub,?_,?_,good⟩
    · have hW : W.card ≤ (h+1)*L.card := calc
        _ ≤ L.card + (shift U L).card := card_union_le ..
        _ ≤ L.card + h*L.card := Nat.add_le_add_left
          ((shift_card U L).trans (Nat.mul_le_mul_right _ ok.1)) _
        _ = _ := by ring
      rw [pow_succ,Nat.mul_assoc]
      exact size.trans (Nat.mul_le_mul_left _ hW)
    intro v hv
    rw [Nat.succ_mul]
    have := time v hv
    omega

end Cerny189.Follow
