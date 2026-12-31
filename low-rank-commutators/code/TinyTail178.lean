/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TailGap178

/-!
# A weighted bound on all distinctions surviving a single rank drop
-/

@[expose] public section

noncomputable section

namespace Cerny177.Waves

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w t : List A} {b : A} {y z p q : Q} {f : Q → ℝ} {h : Q → Q} {P : Finset ℕ}
    {r e x β : ℝ} {L : ℕ}

variable {n H : ℕ}

theorem aligned_split (c : Gap δ b t v y) (same : Aligned δ b t v y) :
    More δ (t++v) y (ret (δ b)) id ∨ More δ (t++v) y id (ret (δ b)) := by
  obtain ⟨i,hi⟩ := c.some_diff
  by_cases a : run δ (t++v) i = y
  · have qa : run δ (t++v) (ret (δ b) i) ≠ y := fun q ↦ hi (iff_of_true a q)
    right
    refine ⟨fun j hj ↦ ?_,i,a,qa⟩
    change run δ (t++v) j = y
    by_contra no
    exact no ((same i j hi (fun eq ↦ no (eq.mpr hj))).mp a)
  left
  have qa : run δ (t++v) (ret (δ b) i) = y := by
    by_contra neg
    exact hi (iff_of_false a neg)
  refine ⟨fun j hj ↦ ?_,i,qa,a⟩
  by_contra no
  exact a ((same i j hi (fun eq ↦ no (eq.mp hj))).mpr hj)

theorem aligned_force (c : Gap δ b t v y) (same : Aligned δ b t v y)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mass_floor : β * Fintype.card Q ≤ mass f) :
    ∃ u : List A, u.length ≤ Fintype.card Q ∧
      β ≤ |virtualAt δ (ret (δ b)) (act δ u f) (t++v) y - act δ (u++t++v) f y| := by
  have base (u : List A) : virtualAt δ id (act δ u f) (t++v) y = act δ (u++t++v) f y := by
    rw [List.append_assoc,act_cat]
    rfl
  rcases aligned_split c same with a|a
  · obtain ⟨u,hu,p⟩ := a.damage sc nn mass_floor
    rw [base] at p
    exact ⟨u,hu,p.trans (le_abs_self _)⟩
  obtain ⟨u,hu,p⟩ := a.damage sc nn mass_floor
  rw [base] at p
  refine ⟨u,hu,?_⟩
  rw [abs_sub_comm]
  exact p.trans (le_abs_self _)

theorem aligned_scale (c : Gap δ b t v y) (same : Aligned δ b t v y)
    (lt : t.length ≤ 2*Fintype.card Q) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (pb : 0 ≤ β) (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1 - 1/(2*H*n:ℝ)) e)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 5 ≤ H) :
    β^2 ≤ 32*H*n*e^2 := by
  have ph : 1 ≤ H := by omega
  obtain ⟨hr,hu⟩ := good_discount pos ph
  obtain ⟨u,lu,hit⟩ := aligned_force c same sc nn mass_floor
  let L := 2*(∑ d ∈ periods (δ b),d) + u.length + t.length
  have cost : L ≤ H*n := by
    have q := periods_sum (δ b)
    apply le_trans _ (Nat.mul_le_mul_right n budget)
    unfold L
    omega
  apply rational_price pos ph cost
  apply le_trans _ (c.weighted s hr hu u)
  rw [mul_right_comm,mul_pow _ (_-_),mul_comm (β^2)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr.le hu.le))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact sq_le_sq.mpr ((abs_of_nonneg pb).le.trans hit)

/-- If the column and its periodic representatives disagree on the h-th
image, there is a short observable difference with no cancellation. -/
theorem tail_split (b : A) (h : ℕ)
    (step : (out δ (List.replicate h b)).card ≤
      (out δ (List.replicate (h+1) b)).card+1)
    (z : Q) (hz : z ∈ out δ (List.replicate h b)) (t : List A)
    (diff : ¬ (run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y)) :
    ∃ w : List A, w.length ≤ 2*Fintype.card Q ∧ Gap δ b w v y ∧ Aligned δ b w v y := by
  have visible : ∃ i, run δ v i = y := by
    by_contra! no
    exact diff (by rw [run_cat]; exact iff_of_false (no _) (no _))
  obtain ⟨a,la,ne⟩ := short_test δ (p := z) (q := ret (δ b) z) v y visible ⟨t,diff⟩
  obtain ⟨i,rfl⟩ := (layer_mem δ b h z).mp hz
  obtain ⟨j,le,lj,xj,same⟩ :=
    tail_last (δ b) (fun x ↦ run δ (a++v) x = y) h ⟨i,ne⟩
  have gap : Gap δ b (List.replicate j b ++ a) v y := by
    constructor
    · simpa only [List.append_assoc,run_cat,Function.comp_apply,reps] using xj
    · simpa only [List.append_assoc,run_cat,Function.comp_apply,reps] using same
  exact ⟨_,by rw [List.length_append,List.length_replicate]; omega,
    gap,layer_aligned h j step le gap⟩

/-- All observations agree with the periodic projection on the prescribed
power image. There is no bound on h or on the test length. -/
theorem tail_equiv (b : A) (h : ℕ)
    (step : (out δ (List.replicate h b)).card ≤
      (out δ (List.replicate (h+1) b)).card+1)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mass_floor : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (1-1/(2*H*n:ℝ)) e)
    (size : Fintype.card Q = n) (pos : 0 < n) (budget : 5 ≤ H)
    (tiny : 32*H*n*e^2 < β^2) (z : Q) (hz : z ∈ out δ (List.replicate h b))
    (t : List A) : run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y := by
  by_contra diff
  obtain ⟨w,lw,gap,same⟩ := tail_split b h step z hz t diff
  exact tiny.not_ge (aligned_scale gap same lw sc nn pb mass_floor s size pos budget)

#print axioms aligned_scale
#print axioms tail_split
#print axioms tail_equiv

end Cerny177.Waves
