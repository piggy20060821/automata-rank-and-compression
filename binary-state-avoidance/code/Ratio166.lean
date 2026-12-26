/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Charges166

/-!
# A weighted one-candidate estimate with the earlier observations held fixed
-/

@[expose] public section

noncomputable section

namespace Cerny166

open Finset Pressure
open scoped Classical

variable {m V t k n : ℕ} [NeZero m]
variable {σ τ : Plan m V} {l : List (Step m)} {x y z : Fin m}
    {s : Step m} {A B : Finset (Fin m)} {a b : List (Fin m)}
variable {w : Plan m V → ℕ}

def fee (V k t : ℕ) := 3*V*t+1+(3*k+1)*t

omit [NeZero m] in
theorem flat_sum (hv : 0 < V) (hm : m = V*V) (A : Finset (Fin m)) (u : ℕ) :
    (∑ x, ∑ _y ∈ row V x, if x ∈ A then u else 0) = V*(A.card*u) := by
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,row_card hv hm,← mul_sum]
  rw [Fintype.sum_extend_by_zero,sum_const_nat (m:=u) (fun _ _ ↦ rfl)]

theorem fee_bound (σ : Plan m V) (l : List (Step m)) (A : Finset (Fin m)) (u : ℕ)
    (hv : 0 < V) (hm : m = V*V) :
    (∑ x, ∑ y ∈ row V x, faultCost σ l A x y u) ≤ V*(fee V A.card l.length * u) := by
  have six : (∑ x, ∑ y ∈ row V x, if y ∈ answers σ l x then u else 0) ≤ m*(l.length*u) := by
    have a := sum_le_sum (s:=univ) (fun x _ ↦ arc_bound σ l x u)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Fintype.card_fin] using a
  simp only [faultCost,sum_add_distrib,← mul_sum]
  rw [flat_sum hv hm,rows_sum hv hm]
  apply (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left V (Nat.mul_le_mul_right u (simple_size σ l A hv hm)))
    (Nat.mul_le_mul_right (V*u) (exposed_size σ l A))) (Nat.mul_le_mul_left 2 six)).trans
  unfold fee
  rw [show m*(l.length*u) = (V*V)*(l.length*u) by exact congrArg (· * (l.length*u)) hm]
  exact le_of_eq (by ring)

omit [NeZero m] in
theorem shift_outer {ι : Type*} [Fintype ι] (f : ι → Fin m → Fin m → ℕ) :
    (∑ x, ∑ y ∈ row V x, ∑ i, f i x y) = ∑ i, ∑ x, ∑ y ∈ row V x, f i x y := by
  have e (x) : (∑ y ∈ row V x, ∑ i, f i x y) =
      ∑ i, ∑ y ∈ row V x, f i x y := sum_comm
  simp_rw [e]
  exact sum_comm

theorem sum_rejected (vis : visible w l A) (hv : 0 < V) (hm : m = V*V) :
    (∑ σ, ∑ x, if reject σ l A x then w σ else 0) ≤ fee V A.card l.length * ∑ σ, w σ := by
  have e (x : Fin m) : (∑ y ∈ row V x, ∑ σ, if reject σ l A x then w σ else 0) ≤
      (∑ y ∈ row V x, ∑ σ, faultCost σ l A x y (w σ)) := by
    apply sum_le_sum
    exact fun _ h ↦ sum_swap vis h
  have r := sum_le_sum (s:=univ) (fun x _ ↦ e x)
  rw [shift_outer (fun σ x y ↦ faultCost σ l A x y (w σ))] at r
  have h := r.trans (sum_le_sum (s:=univ) (fun σ _ ↦ fee_bound σ l A (w σ) hv hm))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,row_card hv hm,← mul_sum] at h
  rw [sum_comm]
  exact Nat.le_of_mul_le_mul_left h hv

#print axioms sum_rejected

end Cerny166
