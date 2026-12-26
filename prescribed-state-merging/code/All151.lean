/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Connected151

/-!
# Subcubic attainment of every possible rank target with letter defect at most two
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}


theorem Loss.localize (h : Loss δ d) (cl : Closed δ S) : Loss (localAction cl) d := by
  intro a
  rw [Fintype.card_coe,local_rank]
  have c := restrict_size δ [a] S
  have b := card_le_univ S
  have j := h a
  omega

theorem Loss.bound (h : Loss δ 2)
    (ps : 1 ≤ s) (enough : s * orderBound s ≤ Fintype.card Q)
    (possible : ∃ v, (out δ v).card ≤ r) :
    ∃ w : List A, s*w.length ≤ Fintype.card Q^3 ∧ (out δ w).card ≤ r := by
  obtain ⟨v,z⟩ := possible
  let n := Fintype.card Q
  have tn := (order_low ps (n:=orderBound s) le_rfl).2.2
  have base : 0 < 4*s*(2*(4*s)) := by positivity
  have sn : s ≤ n := (Nat.le_mul_of_pos_right s (show 0 < orderBound s by omega)).trans enough
  have localCost (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s (n*n) v := by
    by_cases small : s*S.card ≤ n
    · exact small_price cl small v
    have e : orderBound s ≤ S.card :=
      Nat.le_of_mul_le_mul_left (enough.trans (le_of_not_ge small)) ps
    obtain ⟨w,t,b⟩ := connected (h.localize cl) (local_sc cl sc) ps (by rwa [Fintype.card_coe]) v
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

section

variable {I₀ : Type*} {Q₀ A₀ : I₀ → Type*}
    [∀ i, Fintype (Q₀ i)] [∀ i, DecidableEq (Q₀ i)] {δ₀ : ∀ i, A₀ i → Q₀ i → Q₀ i}

/-- Any indexed family qualifies. The same threshold works for all
alphabets, all targets and all actions in the family. -/
theorem loss_two_subcubic (h : ∀ i, Loss (δ₀ i) 2) : Subcubic δ₀ := by
  intro s p
  exact ⟨s * orderBound s,fun i e _ ↦ (h i).bound p e⟩


theorem loss_two_reset (h : ∀ i, Loss (δ₀ i) 2) :
    ResetSubcubic δ₀ := reset_of_all (loss_two_subcubic h)

end

#print axioms Loss.bound
#print axioms loss_two_subcubic
#print axioms loss_two_reset

end Cerny151
