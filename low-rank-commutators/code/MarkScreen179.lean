/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPackets179

/-!
# Paying for all affine readings with copies of actual actions
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ G : Law A} {σ : ℝ} {U : Q → List A} {y : Q}
  {q : Probe δ P μ S ρ → ℝ}

def marked (U : Q → List A) (q : Probe δ P μ S ρ → ℝ) :=
  batch q firstWord + batch q (fun i ↦ U (mark i))

theorem Joint.screen (h : Joint δ P μ S ρ U q) (prob : Prob μ) (gen : Generated G)
    (sp : 0 < σ) (tp : 0 < τ)
    (cap : 8 ≤ (Fintype.card Q:ℝ)*ρ*τ) (eu : 16*ε ≤ ρ*τ)
    (small : 8*ε ≤ ρ^2) (el : 0 ≤ ε) (ec : 2*ε ≤ 1)
    (pay : 64*((Fintype.card Q:ℝ)+1)*τ*k ≤ ρ^3)
    (center : misses δ P G v y ≤ ε)
    (near : ∀ a ∈ S, |error δ v (raw δ P (post μ a)) y| ≤ 2*ε)
    (held_ok : ∀ a ∈ S, |error δ v (held δ P (post μ a)) y| ≤ 2*ε)
    (refs : ∀ x, misses δ P (post μ (U x)) v y ≤ ρ^2/4)
    (cheap : marked U q (fun a ↦ bill δ P G (post μ a) v y σ τ) < k) :
    ∀ a ∈ S, misses δ P (post μ a) v y ≤ 2*ρ*(fibre δ v y).card + 2*ε := by
  intro a ha
  by_contra! bad
  have fail : 2*ρ*(fibre δ v y).card <
      misses δ P (post μ a) v y + error δ v (held δ P (post μ a)) y := by
    linarith only [bad,(abs_le.mp (held_ok a ha)).1]
  have check := h.detect v y (incline δ P G v y τ excess) (incline δ P G v y τ lack)
    (misses δ P G v y) ε τ (Fintype.card Q) tp (Nat.cast_nonneg _) cap eu center el ec small
    (incline_range δ P gen v y tp excess excess_nn)
    (incline_range δ P gen v y tp lack lack_nn)
    (fun u hu ↦ (abs_le.mp (near u hu)).2) refs ⟨a,ha,fail⟩
  have each (i : Probe δ P μ S ρ) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (bill_each δ P gen (prob.gen.post (firstWord i)) v y sp tp (mark i))
        (bill_each δ P gen (prob.gen.post (U (mark i))) v y sp tp (mark i))) (h.nn i)
  have joint := sum_le_sum (s:=univ) fun i _ ↦ each i
  have scale : 0 < 64*((Fintype.card Q:ℝ)+1)*τ := by positivity
  have finish := check.trans (mul_le_mul_of_nonneg_left joint scale.le)
  rw [marked,LinearMap.add_apply,batch_val,batch_val,← sum_add_distrib] at cheap
  simp only [← mul_add] at cheap
  exact not_lt_of_ge (pay.trans finish) (mul_lt_mul_of_pos_left cheap scale)

#print axioms Joint.screen

end Cerny179.Mark
