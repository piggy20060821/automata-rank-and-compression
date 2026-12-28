/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import InputTest177

/-!
# Uniform subcubic time from a finite exclusion of short protected images
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

variable {H : ClassTest.{uQ,uA}}

/-- A proposed exclusion at denominator 16K forces one fixed rank jump on
every sufficiently large slow action. Its location is uniform over the class. -/
theorem force_band (pa : 1 ≤ a) (ak : 2*a ≤ K) (ex : Excludes H a (16*K) j) :
    ∃ h ≥ 2*a, ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA}
      [Fintype Q] [DecidableEq Q] [Nonempty Q] (δ : A → Q → Q) (z : List A),
      H Q A δ z → TransitiveAction δ → Slow δ a #(out δ z) → N ≤ Fintype.card Q →
      Fintype.card Q < 600*a*(best δ ((Fintype.card Q)^3/h) - best δ ((Fintype.card Q)^3/K)) := by
  let h := max (2*a) ((11*j+1)*4^(11*j+1))
  refine ⟨h,le_max_left ..,max h (max K j),?_⟩
  intro Q A _ _ _ δ z ok sc slow size
  by_contra! thin
  obtain ⟨p,hard,cheap,large⟩ := hard_band (j:=j) (h:=h) sc slow rfl pa ak (by omega)
    (le_max_right ..) (by omega : h ≤ Fintype.card Q) thin
  exact ex δ z p ok sc slow (by omega) hard cheap large

/-- Each new denominator is fixed before any particular action is chosen. -/
theorem climb (pa : 1 ≤ a) (deny : ∀ L : ℕ, 1 ≤ L → ∃ j, Excludes H a L j)
    (i : ℕ) :
    ∃ K ≥ 2*a, ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA}
      [Fintype Q] [DecidableEq Q] [Nonempty Q] (δ : A → Q → Q) (z : List A),
      H Q A δ z → TransitiveAction δ → Slow δ a #(out δ z) → N ≤ Fintype.card Q →
      i * Fintype.card Q ≤ 600*a*best δ ((Fintype.card Q)^3/K) := by
  induction i with
  | zero =>
    refine ⟨2*a,le_rfl,0,?_⟩
    intros
    simp
  | succ i ih =>
    obtain ⟨K,ak,N,prev⟩ := ih
    obtain ⟨j,ex⟩ := deny (16*K) (by omega)
    obtain ⟨h,ah,M,next⟩ := force_band pa ak ex
    refine ⟨h,ah,max N M,?_⟩
    intro Q A _ _ _ δ z ok sc slow big
    have first := prev δ z ok sc slow ((le_max_left ..).trans big)
    have jump := next δ z ok sc slow ((le_max_right ..).trans big)
    rw [Nat.mul_sub] at jump
    rw [Nat.succ_mul]
    omega

/-- To get a uniform subcubic estimate on any class, it is enough to
exclude the stated short protected images at each fixed positive price. -/
theorem uniform_short (deny : ∀ a L : ℕ, 1 ≤ a → 1 ≤ L → ∃ j, Excludes H a L j) :
    Uniform H := by
  intro a pa
  obtain ⟨K,_,N,bound⟩ := climb pa (fun L pl ↦ deny a L pa pl) (600*a+1)
  refine ⟨N,?_⟩
  intro Q A _ _ _ δ z ok sc big
  by_contra! bad
  have slow : Slow δ a #(out δ z) := ⟨⟨z,le_rfl⟩,bad⟩
  have rise := bound δ z ok sc slow big
  have cap := Nat.mul_le_mul_left (600*a) (best_bound δ ((Fintype.card Q)^3/K))
  have pos : 0 < Fintype.card Q := Fintype.card_pos
  rw [Nat.succ_mul] at rise
  omega

theorem on_failure (bad : ¬ Uniform H) :
    ∃ a L : ℕ, 1 ≤ a ∧ 1 ≤ L ∧ ∀ j, ¬ Excludes H a L j := by
  by_contra! miss
  exact bad (uniform_short miss)

#print axioms uniform_short
#print axioms on_failure

end Cerny177.Short
