/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import HingeBill180

/-!
# Adding the prices on every output of the original prefix
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

variable {μ G : Law A} {y : Q}

theorem spread_total (h : Prob μ) (ne : S.Nonempty) (lim : ∀ a ∈ S, a.length ≤ L)
    (gp : 0 < γ) (pay : Limit δ P p γ τ B μ)
    (high : B-γ+4*γ*w.length < hinge δ P (blend μ S) (w++p) τ + 4*γ*cost (blend μ S)) :
    (∑ y ∈ P, spread δ P μ S (w++p) τ y) ≤ S.card * (γ*(8*L+1)) := by
  have each (a : List A) (ha : a ∈ S) :
      hinge δ P (post μ a) (w++p) τ + 4*γ*cost (post μ a)
      ≤ B+4*γ*w.length+8*γ*L :=
    (pay.shift h _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lim a ha)) (by positivity)) _)
  have s := sum_le_sum each
  have eq : (S.card:ℝ)*cost (blend μ S) = ∑ a ∈ S, cost (post μ a) := blend_eq _ ne _
  rw [sum_add_distrib,← mul_sum,← eq,sum_const,nsmul_eq_mul] at s
  rw [show (∑ y ∈ P, spread δ P μ S (w++p) τ y) =
      (∑ a ∈ S, hinge δ P (post μ a) (w++p) τ) -
        (S.card:ℝ)*hinge δ P (blend μ S) (w++p) τ by
    simp only [spread,hinge,sum_sub_distrib,← mul_sum]
    rw [sum_comm]]
  linarith only [s,mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg (α:=ℝ) S.card)]

theorem all_charged (h : Prob μ) (ne : S.Nonempty) (tp : 0 < τ) (tl : τ ≤ 1)
    (active : ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
      ∃ a ∈ S, 2*τ ≤ misses δ P (post μ a) v y) (v : List A) :
    ((P.card:ℝ) - (out δ z).card)*τ ≤
      (∑ y ∈ P, misses δ P (blend μ S) v y) + ∑ y ∈ P, spread δ P μ S v τ y := by
  let Y := P \ out δ (z++v)
  have cnt : (P.card:ℝ) ≤ Y.card + ((out δ z).card:ℝ) := by
    have b : (out δ (z++v)).card ≤ (out δ z).card := by
      unfold out
      rw [go_append]
      exact card_image_le
    have incl : P ⊆ Y ∪ out δ (z++v) := by
      intro y m
      by_cases q : y ∈ out δ (z++v)
      · exact mem_union_right _ q
      exact mem_union_left _ (mem_sdiff.mpr ⟨m,q⟩)
    exact_mod_cast (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left b Y.card))
  let f := fun y ↦ misses δ P (blend μ S) v y + spread δ P μ S v τ y
  have each (y : Q) (hy : y ∈ Y) : τ ≤ f y :=
    charge_one δ P h ne tl v y fun vis ↦ active v y vis (mem_sdiff.mp hy).2
  have nn (y : Q) : 0 ≤ f y := add_nonneg (misses_range δ P (blend_prob h ne) v y).1
    (spread_nn δ P μ v ne τ y)
  have t := (sum_le_sum each).trans (sum_le_sum_of_subset_of_nonneg
    (show Y ⊆ P from sdiff_subset) (fun y _ _ ↦ nn y))
  rw [sum_const,nsmul_eq_mul] at t
  rw [← sum_add_distrib]
  exact (mul_le_mul_of_nonneg_right (by linarith only [cnt] :
    (P.card:ℝ)-(out δ z).card ≤ Y.card) tp.le).trans t

#print axioms all_charged

end Cerny180.Thin
