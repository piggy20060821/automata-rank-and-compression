/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Differ156

/-!
# Excluding all short nontrivial transfers in a long interval
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

/-- One insertion, plus ordinary motion before or after it,
provides all the operations required for uniform growth. -/
theorem Transfer.force (p : Transfer δ L T v R P) (r : R.Nonempty) (d : P.Nonempty)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    (time : L+(v.length+(Fintype.card Q-1)) ≤ T) :
    Forcing δ L T (v.length+(Fintype.card Q-1)) := by
  constructor
  · intro x
    obtain ⟨z,t⟩ := r
    obtain ⟨u,h,a⟩ := sc.short z x
    refine ⟨v++u,_,_,p.chain (plain δ u L T) (by rw [List.length_append];omega),
      by rw [List.length_append];omega,?_⟩
    exact mem_union_right _ (mem_image.mpr ⟨z,mem_inter.mpr ⟨t,mem_univ _⟩,a⟩)
  intro X f
  obtain ⟨u,h,e⟩ := p.improve r d sc reset f
  refine ⟨u++v,_,_,(plain δ u L T).chain p (by rw [List.length_append];omega),
    by rw [List.length_append];omega,?_⟩
  rw [repr]
  have eq : liftSet δ u ∅ univ X = X.image (run δ u) := by simp [liftSet]
  rwa [eq]

theorem Transfer.excluded (p : Transfer δ L T v R P) (r : R.Nonempty) (d : P.Nonempty)
    (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ u : List A, ∀ x y, run δ u x = run δ u y)
    {a c : ℕ} (pos : 0 < a) (cp : 0 < c)
    (size : 2 ≤ Fintype.card Q) (big : bound a c ≤ Fintype.card Q)
    (cheap : v.length+Fintype.card Q ≤ c*Fintype.card Q)
    (time : L+Fintype.card Q^2/a ≤ T) : False := by
  have cc : c*Fintype.card Q ≤ Fintype.card Q^2/a := by
    have e : c*a ≤ density (a*c^2) := by
      have u : c*a ≤ 72*(a*c^2) := by
        calc
          _ = 1*(a*c) := by ring
          _ ≤ 72*(a*(c*c)) := Nat.mul_le_mul (by decide)
            (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left c cp))
          _ = _ := by ring
      have p : 0 < 72*(a*c^2) := by positivity
      unfold density
      rw [pow_succ]
      exact u.trans ((Nat.le_mul_of_pos_left _ (pow_pos p 2)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right _ (e.trans ((max_le_iff.mp big).1))
  exact (p.force r d sc reset (by omega)).impossible pos cp size big (by omega) (by omega) time

#print axioms Transfer.force
#print axioms Transfer.excluded

end Growth

end Cerny156
