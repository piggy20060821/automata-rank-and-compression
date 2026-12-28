/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Anchors192
public import Power192
public import LocalCycles191

/-!
# Paying for transient states and separate terminal components
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

open Cerny110 Light

/-- Each terminal component may have a different lottery and a different family
of at most q uniform distributions. Costs on small components are paid directly. -/
def Regional (δ : A → Q → Q) (q b : ℕ) : Prop :=
  ∀ (S : Finset Q) (cl : Closed δ S), Inside δ S → S.Nonempty →
    ∃ (I J : Type uQ) (_ : Fintype I) (_ : Fintype J),
      Nonempty I ∧ Nonempty (Protocol (localAction cl) q ((2*b+1)*Fintype.card (↥S)) I J)

variable {s : ℕ}

theorem Regional.local_time (regionalWitness : Regional δ q b) (cl : Closed δ S) (sc : Inside δ S)
    (live : S.Nonempty) (h : Scale q S.card t s) (z : List A) :
    RegionCost δ S s ((4*b+3)*(Fintype.card Q)^2) z := by
  have ne : Nonempty (↥S) := by
    obtain ⟨x,hx⟩ := live
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨I,J,hi,hj,li,⟨P⟩⟩ := regionalWitness S cl sc live
  obtain ⟨w,ok,fee⟩ := P.rank_time (local_sc cl sc) (t:=t) (s:=s)
    (by rwa [Fintype.card_coe]) z
  rw [local_rank,local_rank] at ok
  rw [Fintype.card_coe] at fee
  refine ⟨w,fee.trans ?_,ok⟩
  calc
    _ = S.card * ((4*b+3)*S.card^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_univ S) 2))

theorem Regional.global_time (regionalWitness : Regional δ q b)
    (hq : 1 ≤ q) (ht : 1 ≤ t) (base : 16*q*(t+1) ≤ s)
    (size : s^((8*q)^(q+1)+1) ≤ Fintype.card Q)
    (bits : 2*q^2*Fintype.card Q ≤ 2^t) (z : List A) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧ s*w.length ≤ (4*b+3)*(Fintype.card Q)^3 := by
  let n := Fintype.card Q
  have rate : n*n ≤ (4*b+3)*n^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have inner (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s ((4*b+3)*n^2) z := by
    by_cases sm : s*S.card ≤ n
    · obtain ⟨w,fee,done⟩ := small_price cl sm z
      exact ⟨w,fee.trans (Nat.mul_le_mul_left _ rate),done⟩
    have live : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
      ((Nat.zero_le n).trans_lt (lt_of_not_ge sm)))
    exact regionalWitness.local_time cl sc live ⟨hq,ht,base,large_share size (lt_of_not_ge sm),
      (Nat.mul_le_mul_left _ (card_le_univ _)).trans bits⟩ z
  have le : s ≤ n := (Nat.le_self_pow (Nat.succ_ne_zero _) _).trans size
  obtain ⟨w,cost,ok⟩ := combine ((Nat.mul_le_mul_right _ le).trans rate) inner
    (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at cost
  exact ⟨w,ok,cost.trans_eq (by dsimp [n]; ring)⟩

#print axioms Regional.global_time

end Many

end Cerny192
