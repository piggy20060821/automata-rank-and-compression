/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EarlySlope177

/-!
# Every sufficiently low positive price buys a short optimal prefix
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

/-- Compare with an actual rank-minimizer at an arbitrary earlier budget. -/
theorem compare_time (pw : Priced δ c w) (pc : 0 ≤ c) (U : ℕ) :
    (w.length : ℝ) ≤ U+c*((best δ U:ℝ)-best δ w.length) := by
  obtain ⟨u,hu,eq⟩ := best_attain δ U
  have bill := pw u
  rw [eq] at bill
  have low : (best δ w.length:ℝ) ≤ #(out δ w) := Nat.cast_le.mpr (best_le δ le_rfl)
  have cheap : (u.length : ℝ) ≤ U := Nat.cast_le.mpr hu
  linarith only [bill,cheap,mul_le_mul_of_nonneg_left low pc]

theorem initial_price (pw : Priced δ c w) (pc : 0 ≤ c) :
    (w.length : ℝ) ≤ c*Fintype.card Q := by
  have start := pw.base 0
  simp only [due,Nat.cast_zero,sub_zero] at start
  exact (le_add_of_nonneg_right (mul_nonneg pc (Nat.cast_nonneg _))).trans start

variable [Nonempty Q]

/-- Every optimum is short, with a single rank-change error. -/
theorem short_cost (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (narrow : 300*(best δ U - best δ B) ≤ best δ B)
    (start : n^2 ≤ U) (pc : 0 < c) (cap : 8*c*n ≤ B)
    (pw : Priced δ c w) :
    (w.length : ℝ) ≤ 7*U + 4*c*((best δ U:ℝ)-best δ (2*U+2*n^2)) := by
  let T := 2*U+2*n^2
  have un : 0 < n := nq.symm ▸ Fintype.card_pos
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr un
  have bp : 0 < (B:ℝ) := lt_of_lt_of_le (by positivity) cap
  have early : 0 ≤ (best δ U:ℝ)-best δ T :=
    sub_nonneg.mpr (Nat.cast_le.mpr (best_anti δ (by unfold T;omega)))
  by_cases small : w.length ≤ T
  · have easy : (w.length : ℝ) ≤ 7*U := by
      exact_mod_cast (show w.length ≤ 7*U by unfold T at small;omega)
    exact easy.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) early))
  have tw : T ≤ w.length := (lt_of_not_ge small).le
  have toplen := initial_price pw pc.le
  rw [←nq] at toplen
  have wb : w.length ≤ B := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [toplen,cap,(Nat.cast_nonneg w.length : (0:ℝ) ≤ _)]
  have slope := slope_with_error sc nq narrow (show T = 2*U+2*n^2 from rfl) tw wb
  have full : (best δ U:ℝ)-best δ B ≤ n := by
    have low : (best δ U:ℝ) ≤ n := Nat.cast_le.mpr ((best_bound _ _).trans nq.ge)
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans low
  have larg : (n:ℝ)^2 ≤ U := by exact_mod_cast start
  have scale : 8*c*((w.length:ℝ)+3*U+2*(n:ℝ)^2)*((best δ U:ℝ)-best δ B)
      ≤ (B:ℝ)*((w.length:ℝ)+5*U) := by
    calc
      _ ≤ 8*c*((w.length:ℝ)+3*U+2*(n:ℝ)^2)*n :=
        mul_le_mul_of_nonneg_left full (by positivity)
      _ = (8*c*n)*((w.length:ℝ)+3*U+2*(n:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul cap (by linarith only [larg]) (by positivity) bp.le
  have a := mul_le_mul_of_nonneg_left (compare_time pw pc.le U) bp.le
  have b := mul_le_mul_of_nonneg_left slope pc.le
  apply le_of_mul_le_mul_left _ bp
  unfold T at b
  linarith only [a,b,scale]

#print axioms short_cost

end Cerny177.Short
