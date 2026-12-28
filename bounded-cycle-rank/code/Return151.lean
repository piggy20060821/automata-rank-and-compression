/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Arithmetic151
public import Matching151

/-!
# A rectangle of cyclic points has a simultaneous return through any chosen corner
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


open Function

omit [Fintype Q] [DecidableEq Q] in
theorem jump (δ : A → Q → Q) (a : A) (k : ℕ) (x : Q) :
    run δ (List.replicate k a) x = (δ a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,run_cons,ih,iterate_succ_apply]

omit [Fintype Q] [DecidableEq Q] in
theorem periodic_step {f : Q → Q} (h : x ∈ periodicPts f) (t : ℕ) :
    f^[t] x ∈ periodicPts f := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iterate_succ_apply']
    obtain ⟨i,d,e⟩ := mem_periodicPts.mp ih
    exact mk_mem_periodicPts d e.apply

theorem Rect.pow (r : Rect δ S x p y q) (a : A) (k : ℕ) :
    Rect δ S ((δ a)^[k] x) ((δ a)^[k] p) ((δ a)^[k] y) ((δ a)^[k] q) := by
  simpa only [jump] using r.act (List.replicate k a)

theorem Rect.fix (r : Rect δ S x p y q) (s : Separates δ S T)
    (c : IsPeriodicPt (δ a) k p) (d : IsPeriodicPt (δ a) k y)
    (e : IsPeriodicPt (δ a) k q) : IsPeriodicPt (δ a) k x := by
  have t := r.pow a k
  rw [c.eq,d.eq,e.eq] at t
  apply s.ext
  intro f m
  exact add_right_cancel ((t f m).trans (r f m).symm)

theorem Rect.early (r : Rect δ S x p y q) (s : Separates δ S T)
    (m : x ∈ periodicPts (δ a)) (u : p ∈ periodicPts (δ a))
    (v : y ∈ periodicPts (δ a)) (z : q ∈ periodicPts (δ a))
    (lim : Fintype.card Q ^ 5 ≤ h^3) :
    ∃ k : ℕ, 0 < k ∧ k ≤ h ∧ (δ a)^[k] x = x ∧
      ((δ a)^[k] p = p ∨ (δ a)^[k] y = y ∨ (δ a)^[k] q = q) := by
  let d := minimalPeriod (δ a)
  have t : d x ∣ d p * d y * d q := by
    apply IsPeriodicPt.minimalPeriod_dvd
    apply r.fix s
    · apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_right (d p) (d y)) (d q)
    · apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_left (d y) (d p)) (d q)
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_left (d q) _)
  have g (i : Q) : d i ≤ Fintype.card Q := minimalPeriod_le_card
  have b (i : Q) (hi : i ∈ periodicPts (δ a)) : 0 < d i :=
    minimalPeriod_pos_of_mem_periodicPts hi
  have f (i : Q) : (δ a)^[Nat.lcm (d x) (d i)] x = x :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_left ..)
  have f' (i : Q) : (δ a)^[Nat.lcm (d x) (d i)] i = i :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_right ..)
  rcases three_periods (b x m) (g x) (g p) (g y) (g q) t lim with k|k|k
  · exact ⟨_,Nat.lcm_pos (b x m) (b p u),k,f p,Or.inl (f' p)⟩
  · exact ⟨_,Nat.lcm_pos (b x m) (b y v),k,f y,Or.inr (Or.inl (f' y))⟩
  exact ⟨_,Nat.lcm_pos (b x m) (b q z),k,f q,Or.inr (Or.inr (f' q))⟩

#print axioms Rect.early

end Cerny151
