/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Slope193

/-!
# Paying for all ranks by a reciprocal term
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

omit [Fintype Q] [DecidableEq Q] in
theorem end_step {x y v : ℕ} (big : n < s*m)
    (fee : s^3*v ≤ b*s^2*n^3) (pay : s*x ≤ s*(v+y)+n^3) :
    s^3*x*m+b*s*n^4 ≤ s^3*y*m+(2*b+1)*s^2*n^3*m := by
  have cap : b*s*n^4 ≤ b*s^2*n^3*m := by
    calc
      _ = b*s*n^3*n := by ring
      _ ≤ b*s*n^3*(s*m) := Nat.mul_le_mul_left _ big.le
      _ = _ := by ring
  have p1 := Nat.mul_le_mul_right m fee
  have p2 := Nat.mul_le_mul_right (s^2*m) pay
  nlinarith only [cap,p1,p2]

theorem ShrinkBudget.high (h : ShrinkBudget δ (out δ z).card s b)
    (sn : s ≤ Fintype.card Q) (p : List A)
    (big : Fintype.card Q < s*(out δ p).card) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s^3*w.length*(out δ p).card+b*s*(Fintype.card Q)^4 ≤
        s^3*p.length*(out δ p).card+(2*b+1)*s^2*(Fintype.card Q)^3*(out δ p).card := by
  induction rank : (out δ p).card using Nat.strong_induction_on generalizing p with
  | h m ih =>
    rw [rank] at big
    by_cases done : m ≤ (out δ z).card
    · exact ⟨p,rank.le.trans done,end_step (v:=0) big (by simp) (by simp)⟩
    obtain ⟨u,lt,cost,cheap⟩ := h.drop sn p (by omega) (by rwa [rank])
    rw [rank] at cost lt
    rcases le_or_gt (s*(out δ (u++p)).card) (Fintype.card Q) with near|far
    · obtain ⟨w,goal,time⟩ := small_end z (u++p) near
      rw [List.length_append] at time
      exact ⟨w,goal,end_step big cheap time⟩
    obtain ⟨w,goal,time⟩ := ih _ lt (u++p) far rfl
    rw [List.length_append,Nat.mul_add] at time
    have pk : 0 < (out δ (u++p)).card :=
      Nat.pos_of_ne_zero (fun ez ↦ by rw [ez,mul_zero] at far; omega)
    exact ⟨w,goal,pay_step lt pk cost time⟩

theorem ShrinkBudget.finish (h : ShrinkBudget δ (out δ z).card s b)
    (sn : s ≤ Fintype.card Q) :
    ∃ w, (out δ w).card ≤ (out δ z).card ∧
      s*w.length ≤ (2*b+1)*(Fintype.card Q)^3 := by
  rcases le_or_gt (s*(out δ []).card) (Fintype.card Q) with low|big
  · obtain ⟨w,ok,time⟩ := small_end z [] low
    simp only [List.length_nil,mul_zero,zero_add] at time
    exact ⟨w,ok,time.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
  obtain ⟨w,ok,time⟩ := h.high sn [] big
  simp only [List.length_nil,mul_zero,zero_mul,zero_add] at time
  have pos := Nat.zero_lt_of_lt big
  have pm : 0 < (out δ []).card := Nat.pos_of_mul_pos_left pos
  have ps : 0 < s := Nat.pos_of_mul_pos_right pos
  refine ⟨w,ok,Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (Nat.pow_pos ps (n:=2)) pm)⟩
  nlinarith only [time,Nat.zero_le (b*s*(Fintype.card Q)^4)]

#print axioms ShrinkBudget.finish

end Activity

end Cerny193
