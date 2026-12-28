/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Outside189

/-!
# Testing arbitrary fibre multiplicities with two real-return rank estimates
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


open Cerny167 Cerny169

/-- At every allowed motion there are at most c inputs in excess of q per fibre,
summed over fibres of the same motion. -/
def Cap (δ : A → Q → Q) (R : Finset Q) (z : List A) (B q c : ℕ) :=
  ∀ w : List A, w.length ≤ B → ∀ Y : Finset Q,
    (sources δ R (w++z) Y).card ≤ q*Y.card + c

omit [DecidableEq A] in
theorem from_returns [Nonempty Q] (sc : TransitiveAction δ) (pr : R = out δ p)
    (pz : X = out δ z) {ρ : ℝ} (nn : 0 ≤ ρ) (bal : (R.card : ℝ) = ρ*X.card)
    (budget : (s:ℝ) + ρ*a + R.card/(4:ℝ)^j + max 0 ((R.card : ℝ) - q*X.card) ≤ c)
    (first : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      R.card ≤ (go δ R (w++p)).card + s)
    (second : ∀ w : List A, w.length ≤ j*mixingCost (Fintype.card Q) →
      ∀ u : List A, u.length ≤ B → X.card ≤ (go δ X ((w++p)++(u++z))).card + a) :
    Cap δ R z B q c := by
  obtain ⟨D,_,π,W,b'⟩ := blend sc pr nn bal j
  intro u len P
  let Y := P ∩ X
  let T := sources δ R (u++z) P
  let V := sources δ univ (p++(u++z)) P
  have lower (i : D) : (T.card : ℝ) ≤ (sources δ R (W i) V).card + (s:ℝ) := by
    have b : go δ R (W i++p) ⊆ R := by rw [go_append]; exact (go_sub ..).trans pr.ge
    have h := lower_sources b (first _ (b'.cost i)) (show T ⊆ R from filter_subset ..)
    have sub : sources δ R (W i++p) T ⊆ sources δ R (W i) V := by
      unfold V
      rw [precomp,← List.append_assoc]
      intro x hx
      obtain ⟨xr,hit⟩ := mem_sources.mp hx
      exact mem_sources.mpr ⟨xr,by rw [run_cat]; exact (mem_sources.mp hit).2⟩
    exact_mod_cast h.trans (Nat.add_le_add_right (card_le_card sub) _)
  have upper (i : D) : ((sources δ X (W i) V).card : ℝ) ≤ Y.card + (a:ℝ) := by
    unfold V
    rw [precomp,← List.append_assoc]
    have g := upper_sources (Subset.refl _) (second _ (b'.cost i) _ len) P
    have sub : go δ X ((W i++p)++(u++z)) ⊆ X := by
      rw [← List.append_assoc (W i ++ p) u,go_append]
      exact (go_sub ..).trans pz.ge
    exact_mod_cast g.trans (Nat.add_le_add_right (card_le_card (inter_subset_inter_left sub)) _)
  have lb := b'.law.mono lower
  have ub := b'.law.mono upper
  rw [b'.law.constant,avg_add,b'.law.constant] at lb
  rw [avg_add,b'.law.constant,b'.law.constant] at ub
  have gap : ρ*Y.card ≤ (q:ℝ)*P.card + max 0 ((R.card : ℝ) - q*X.card) := by
    have yx : (Y.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card inter_subset_right
    have yp : (Y.card : ℝ) ≤ P.card := by exact_mod_cast card_le_card inter_subset_left
    have qp := mul_le_mul_of_nonneg_left yp (Nat.cast_nonneg q)
    rcases le_total ρ (q:ℝ) with h|h
    · exact (mul_le_mul h yp (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (le_max_left ..))
    have eq := mul_le_mul_of_nonneg_left yx (sub_nonneg.mpr h)
    linarith only [eq,bal,qp,le_max_right 0 ((R.card : ℝ) - q*X.card)]
  change T.card ≤ _
  have total : (T.card : ℝ) ≤ (q:ℝ)*P.card + c := by
    linarith only [lb,b'.compare V,mul_le_mul_of_nonneg_left ub nn,gap,budget]
  exact_mod_cast total

end Cerny189.Small
