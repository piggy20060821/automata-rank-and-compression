/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceMix192

/-!
# Near the minimum with simultaneous small counts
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

open Light

theorem price_bounds {a t b u v L : ℝ} (large : b < a) (low : b ≤ t)
    (pos : 0 < L) (nn : 0 ≤ u) (light : 2*v ≤ L)
    (bought : L*t + 2*(a-b)*u ≤ L*a + 2*(a-b)*v) :
    t-a ≤ a-b ∧ u ≤ L := by
  have gap := sub_pos.mpr large
  have pay := mul_le_mul_of_nonneg_left light gap.le
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [pay,bought,mul_nonneg gap.le nn]
  · apply le_of_mul_le_mul_left _ gap
    linarith only [pay,bought,mul_le_mul_of_nonneg_left low pos.le]

variable {P : Protocol δ q L I J} {π : I → ℝ} {N B M : ℕ}

/-- A prefix which retains a near-minimum and has small integer counts
simultaneously on every starting set. -/
theorem Steady.near (st : Steady P π)
    (norm : (Fintype.card Q:ℝ) * test S (origin P.R π) ≤ M)
    (pos : 0 < K) (pay : 2*q*(B+1)*M ≤ K)
    (cap : ∀ i, (step P.T)^[N] (freq P.R S) i ≤ (B+1:ℝ) * test S (origin P.R π))
    (smaller : h < test S (origin P.R π))
    (low : ∀ u : List A, u.length ≤ N*L → h ≤ test (pre δ u S) (origin P.R π)) :
    ∃ u : List A, u.length ≤ N*L ∧ (∀ i, digits P.R (pre δ u S) i ≤ K) ∧
      test (pre δ u S) (origin P.R π) - test S (origin P.R π) ≤
        test S (origin P.R π) - h := by
  obtain ⟨u,hu,pr⟩ := st.price N S K (2*(test S (origin P.R π)-h))
  have nn : 0 ≤ width P.R (pre δ u S) := sum_nonneg fun i _ ↦ Nat.cast_nonneg _
  obtain ⟨value,bound⟩ := price_bounds smaller (low u hu) (Nat.cast_pos.mpr pos)
    nn (mean_count P _ cap norm pay) pr
  refine ⟨u,hu,fun i ↦ ?_,value⟩
  exact_mod_cast (digit_le P.R (pre δ u S) i).trans bound

#print axioms Steady.near

end Many

end Cerny192
