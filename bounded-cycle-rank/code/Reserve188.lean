/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FromRank184

/-!
# A second sample pays for the missing marks on each individual complement
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

omit [Fintype Q] in
theorem incoming (δ : A → Q → Q) (v : List A) (sub : Y ⊆ P) :
    (P \ Y).card + (go δ Y v ∩ go δ (P \ Y) v).card ≤
      (sources δ P v (go δ (P \ Y) v)).card := by
  let U := go δ (P \ Y) v
  let H := sources δ Y v U
  have left : go δ Y v ∩ U ⊆ go δ H v := by
    intro y hy
    obtain ⟨a,b⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_go.mp a
    exact mem_go.mpr ⟨x,mem_sources.mpr ⟨hx,b⟩,rfl⟩
  have right : P \ Y ∪ H ⊆ sources δ P v U := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_sources.mpr ⟨(mem_sdiff.mp h).1,run_mem h ..⟩
    · exact mem_sources.mpr ⟨sub (mem_sources.mp h).1,(mem_sources.mp h).2⟩
  have d : Disjoint (P \ Y) H := disjoint_left.mpr fun _ hx hy ↦
    (mem_sdiff.mp hx).2 (mem_sources.mp hy).1
  have a := card_le_card right
  rw [card_union_of_disjoint d] at a
  exact (Nat.add_le_add_left ((card_le_card left).trans (go_le ..)) _).trans a

omit [Fintype Q] in
theorem reserve (sub : Y ⊆ P) (top : go δ P v ⊆ X)
    (bound : ((sources δ P v (go δ (P \ Y) v)).card : ℝ) ≤
      2 * (go δ (P \ Y) v).card + D) :
    lost δ v (P \ Y) ≤ D + (X.card : ℝ) - (go δ Y v).card := by
  have a := incoming δ v sub
  have h : go δ Y v ∪ go δ (P \ Y) v ⊆ X :=
    union_subset ((go_mono δ sub v).trans top)
      ((go_mono δ sdiff_subset v).trans top)
  have b := card_le_card h
  have c := card_union_add_card_inter (go δ Y v) (go δ (P \ Y) v)
  have d : ((P \ Y).card : ℝ) + (go δ Y v).card + (go δ (P \ Y) v).card ≤
      ((sources δ P v (go δ (P \ Y) v)).card : ℝ) + X.card := by
    exact_mod_cast (by omega : (P \ Y).card + (go δ Y v).card + (go δ (P \ Y) v).card ≤
      (sources δ P v (go δ (P \ Y) v)).card + X.card)
  unfold lost
  linarith only [d,bound]

theorem delivery (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ a : List A, a.length ≤ L → P.card ≤ (go δ P (a++p)).card + e)
    (hard : Events.Hard δ X γ) (ng : 0 ≤ γ) (bal : (P.card : ℝ) = ρ * X.card)
    (small : U ⊆ X) (v : List A) :
    ((sources δ P v U).card : ℝ) ≤ 2 * U.card +
      (max 0 ((P.card : ℝ) - 2 * X.card) + e + ε + ρ * (γ * (L + (p.length : ℝ) + v.length))) := by
  have a := b.transport keep hard ng v U
  have c : ∑ x ∈ U, hit π (fun i ↦ go δ X ((W i ++ p) ++ v)) x ≤ (U.card : ℝ) :=
    (sum_le_sum (fun x (_ : x ∈ U) ↦ hit_le_one b.law _ x)).trans_eq (by simp)
  have r : ρ * U.card ≤ 2 * U.card + max 0 ((P.card : ℝ) - 2 * X.card) := by
    rcases le_total ρ 2 with h | h
    · exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg U.card)).trans
        (le_add_of_nonneg_right (le_max_left _ _))
    have u : (U.card : ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card small)
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h),bal,
      le_max_right 0 ((P.card : ℝ) - 2 * X.card)]
  linarith only [a,r,mul_le_mul_of_nonneg_left c b.pos]

#print axioms reserve
#print axioms delivery

end Cerny188.Charts
