/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Whole149
public import Asymptotic110

/-!
# All components and all ranks, with no control on the alphabet size
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny116

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}
variable {s c i r₀ : ℕ}

theorem Nearly.local (h : Nearly δ) (cl : Closed δ S) :
    Nearly (localAction cl) := by
  intro a
  rw [Fintype.card_coe,local_rank]
  have c := restrict_size δ [a] S
  have b := card_le_univ S
  have j := h a
  omega

theorem all_safe (h : ∀ S : Finset Q, ∀ cl : Closed δ S, Inside δ S →
      Safe (localAction cl) (Fintype.card (↥S)))
    (ps : 1 ≤ s) (enough : s * threshold s ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r₀) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ r₀ := by
  obtain ⟨v,z⟩ := possible
  let n := Fintype.card Q
  have tn := threshold_ge ps
  have sn : s ≤ n := (Nat.le_mul_of_pos_right s (show 0 < threshold s by omega)).trans enough
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · exact small_price cl small v
    have e : threshold s ≤ S.card :=
      Nat.le_of_mul_le_mul_left (enough.trans (le_of_not_ge small)) ps
    obtain ⟨w,t,b⟩ := (h S cl sc).rank (local_sc cl sc) ps (by rwa [Fintype.card_coe]) v
    rw [local_rank,local_rank] at b
    rw [Fintype.card_coe] at t
    have a : S.card ≤ n := card_le_univ _
    refine ⟨w,t.trans ?_,b⟩
    rw [pow_succ,sq,Nat.mul_comm (S.card*S.card)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul a a)
  obtain ⟨w,d,q⟩ := combine (Nat.mul_le_mul_right n sn) localCost (S:=univ)
    (fun _ ↦ subset_univ _)
  rw [card_univ] at d
  exact ⟨w,by rw [show Fintype.card Q ^ 3 = n*(n*n) by unfold n; ring]; exact d,q.trans z⟩

theorem Nearly.bound (h : Nearly δ)
    (ps : 1 ≤ s) (enough : s * threshold s ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r₀) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ r₀ :=
  all_safe (fun _ cl _ ↦ ((h.local cl).peel _).safe) ps enough possible

section

variable {I₀ : Type*} {Q₀ A₀ : I₀ → Type*}
    [∀ i, Fintype (Q₀ i)] [∀ i, DecidableEq (Q₀ i)] {δ₀ : ∀ i, A₀ i → Q₀ i → Q₀ i}

/-- Any indexed family qualifies. The same threshold works for all
alphabets, all targets and all actions in the family. -/
theorem nearly_subcubic (h : ∀ i, Nearly (δ₀ i)) : Subcubic δ₀ := by
  intro s p
  exact ⟨s * threshold s,fun i e _ ↦ (h i).bound p e⟩

theorem safe_subcubic (sc : ∀ i, TransitiveAction (δ₀ i))
    (h : ∀ i, Safe (δ₀ i) (Fintype.card (Q₀ i))) : Subcubic δ₀ := by
  intro s p
  refine ⟨threshold s,?_⟩
  rintro i e r ⟨v,c⟩
  obtain ⟨w,t,g⟩ := (h i).rank (sc i) p e v
  exact ⟨w,t,g.trans c⟩

theorem reset_of_all (h : Subcubic δ₀) : ResetSubcubic δ₀ := by
  intro k p
  obtain ⟨N,n⟩ := h k p
  refine ⟨N,?_⟩
  rintro i size ⟨v,m⟩
  obtain ⟨w,c,l⟩ := n i size 1 ⟨v,m.le⟩
  have pos : 0 < Fintype.card (Q₀ i) := (show 0 < (out (δ₀ i) v).card by omega).trans_le
    (card_le_univ _)
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp pos
  have q : 0 < (out (δ₀ i) w).card := card_pos.mpr ⟨_,run_mem (mem_univ x) _ w⟩
  exact ⟨w,c,by omega⟩

theorem nearly_reset (h : ∀ i, Nearly (δ₀ i)) : ResetSubcubic δ₀ :=
  reset_of_all (nearly_subcubic h)

end

#print axioms Nearly.bound
#print axioms nearly_subcubic
#print axioms safe_subcubic
#print axioms nearly_reset

end Cerny149
