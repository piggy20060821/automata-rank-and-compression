/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import UniformCycles

/-!
# Matching the exponent of the connected proof on arbitrary actions

The scale in the counting argument can be chosen separately in every closed
strongly connected set. A local integer power bound then pays its linear
share of the global cost. The exponent loses no unit in the denominator.
-/

@[expose] public section

noncomputable section
namespace Cerny192.Many
open Finset Cerny104 Cerny105 Cerny110 Cerny191.Two Cerny192.Light
open scoped Classical
universe u v

def denominator (q : ℕ) := (8*q)^(q+1)

theorem denominator_pos {q : ℕ} (hq : 1 ≤ q) : 1 ≤ denominator q := by
  unfold denominator
  exact Nat.one_le_pow _ _ (by omega)

/-- Convert a local power estimate into a charge proportional to m.
All arithmetic is integral, including m = 0. -/
theorem proportional {D m n s c l : ℕ} (hd : 1 ≤ D)
    (sm : s^D ≤ n) (mn : m ≤ n) (time : l^D ≤ c^D*m^(3*D-1)) :
    s*l ≤ m*(c*n^2) := by
  have ex : n*m^(3*D-1) ≤ m^D*(n^2)^D := by
    calc
      n*m^(3*D-1) = m^D*(n*m^(2*D-1)) := by
        rw [show 3*D-1 = D+(2*D-1) by omega, pow_add, mul_left_comm]
      _ ≤ m^D*(n*n^(2*D-1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mn _))
      _ = m^D*(n^2)^D := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2*D), pow_mul]
  have h : (s*l)^D ≤ (m*(c*n^2))^D := by
    calc
      (s*l)^D = s^D*l^D := mul_pow _ _ _
      _ ≤ n*(c^D*m^(3*D-1)) := Nat.mul_le_mul sm time
      _ = c^D*(n*m^(3*D-1)) := mul_left_comm _ _ _
      _ ≤ c^D*(m^D*(n^2)^D) := Nat.mul_le_mul_left _ ex
      _ = (m*(c*n^2))^D := by rw [mul_pow, mul_pow c, mul_left_comm]
  by_contra! bad
  exact h.not_gt (Nat.pow_lt_pow_left bad (by omega))

variable {Q : Type u} {A : Type v} [DecidableEq Q] {δ : A → Q → Q}
    {q b base : ℕ}

/-- A uniform local estimate, valid also on small components. -/
theorem Regional.each_power (reg : Regional δ q b) (hq : 1 ≤ q)
    (params : ∀ m ≥ base, ∃ t s : ℕ, 1 ≤ t ∧ 16*q*(t+1) ≤ s ∧
      s^(denominator q) ≤ m ∧ 2*q^2*m ≤ 2^t ∧ m ≤ (2*s)^(denominator q))
    (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) (z : List A) :
    ∃ w, (go δ S w).card ≤ (go δ S z).card ∧
      w.length ^ denominator q ≤ ((base+2)*(4*b+3)) ^ denominator q *
        S.card ^ (3*denominator q-1) := by
  have pd := denominator_pos hq
  rcases le_or_gt S.card base with small|large
  · obtain ⟨w,ok,fee⟩ := cubic (localAction cl) z
    rw [local_rank,local_rank] at ok
    rw [Fintype.card_coe] at fee
    refine ⟨w,ok,(power_small pd small fee).trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      ((Nat.le_add_right base 2).trans (Nat.le_mul_of_pos_right _ (by omega))) _)
  have live : S.Nonempty := card_pos.mp (by omega)
  have ne : Nonempty (↥S) := by
    obtain ⟨x,hx⟩ := live
    exact ⟨⟨x,hx⟩⟩
  obtain ⟨t,s,tp,sp,height,bits,top⟩ := params S.card large.le
  have scale : Scale q (Fintype.card (↥S)) t s := by
    rw [Fintype.card_coe]
    exact ⟨hq,tp,sp,height,bits⟩
  obtain ⟨I,J,hi,hj,li,⟨P⟩⟩ := reg S cl sc live
  obtain ⟨w,ok,fee⟩ := P.rank_time (local_sc cl sc) scale z
  rw [local_rank,local_rank] at ok
  rw [Fintype.card_coe] at fee
  have cost : s*w.length ≤ (4*b+3)*S.card^3 := fee.trans_eq (by ring)
  refine ⟨w,ok,(power_large pd (by omega : 1 ≤ S.card) top cost).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)

/-- A global rank target, with the same power denominator as on one component. -/
theorem regional_exact (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℕ, ∀ {Q : Type u} {A : Type v} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q) (b : ℕ), Regional δ q b →
      ∀ z, ∃ w, (out δ w).card ≤ (out δ z).card ∧
        w.length ^ denominator q ≤ (C*(4*b+3)) ^ denominator q *
          (Fintype.card Q) ^ (3*denominator q-1) := by
  have pd := denominator_pos hq
  obtain ⟨base,params⟩ := parameters_aux hq pd
  refine ⟨2*(base+2),?_⟩
  intro Q A _ _ δ b reg z
  let n := Fintype.card Q
  rcases le_or_gt n base with small|large
  · obtain ⟨w,ok,fee⟩ := cubic δ z
    refine ⟨w,ok,(power_small pd small fee).trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      ((show base ≤ 2*(base+2) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))) _)
  let c := (base+2)*(4*b+3)
  obtain ⟨t,s,_,_,height,_,top⟩ := params n large.le
  have inner (S : Finset Q) (cl : Closed δ S) (sc : Inside δ S) :
      RegionCost δ S s (c*n^2) z := by
    obtain ⟨w,ok,price⟩ := reg.each_power hq params S cl sc z
    exact ⟨w,proportional pd height (card_le_univ S) price,ok⟩
  have sn : s ≤ n := (Nat.le_self_pow (by omega) _).trans height
  have rate : s*n ≤ c*n^2 := by
    rw [sq]
    exact (Nat.mul_le_mul_right _ sn).trans (Nat.le_mul_of_pos_left _ (by unfold c; positivity))
  obtain ⟨w,cost,ok⟩ := combine rate inner (S:=univ) (fun _ ↦ subset_univ _)
  rw [card_univ] at cost
  have h : s*w.length ≤ c*n^3 := cost.trans_eq (by dsimp [n]; ring)
  refine ⟨w,ok,?_⟩
  rw [mul_assoc 2 (base+2)]
  exact power_large pd (by omega : 1 ≤ n) top h

end Cerny192.Many
