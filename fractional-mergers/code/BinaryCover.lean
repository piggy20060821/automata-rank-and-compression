/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import TestLottery

/-!
# Uniform success gives a feasible cover of known cost
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

open Play
variable {V : Type*} [DecidableEq V] [Fintype V] {d L B k : ℕ} {ρ : ℝ}

def score (f : V → V → V) (X A : Finset V) : ℝ :=
  ∑ u, if ∀ x ∈ X, f x u ∈ A then (1:ℝ) else 0

def Covers (f : V → V → V) (A : Finset V) (k : ℕ) (ρ : ℝ) : Prop :=
  ∀ X : Finset V, X.card = k → ρ * Fintype.card V ≤ score f X A

theorem Covers.small {f : V → V → V} {A : Finset V}
    (c : Covers f A k ρ) (kv : k ≤ Fintype.card V) {X : Finset V} (xk : X.card ≤ k) :
    ρ * Fintype.card V ≤ score f X A := by
  obtain ⟨Y,xy,yk⟩ := exists_superset_card_eq xk kv
  refine (c Y yk).trans (sum_le_sum fun u _ ↦ ?_)
  split
  next h =>
    rw [ite_eq_left (show ∀ x ∈ X, f x u ∈ A from fun x hx ↦ h x (xy hx))]
  split <;> norm_num

theorem Covers.nonempty {f : V → V → V} {A : Finset V}
    (c : Covers f A k ρ) (kv : k ≤ Fintype.card V) (kp : 1 ≤ k)
    (rp : 0 < ρ) (o : V) : A.Nonempty := by
  have h := c.small kv (X:={o}) (by simpa using kp)
  have v : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  by_contra! fail
  simp [score,fail] at h
  exact (mul_pos rp v).not_ge h

variable [NeZero L] [NeZero B] (m : Selector V d) (A : Finset V) (o : V)

theorem lottery_cover (dl : d < L) (db : d+2 < B)
    (kv : k ≤ Fintype.card V) (kp : 1 ≤ k) (rp : 0 < ρ)
    (c : Covers (address m L) A k ρ) :
    Joint (machine (L:=L) (B:=B) m A o) k
      (fun _ : V ↦ 1 / (ρ * Fintype.card V)) (trial m L) := by
  have v : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  refine ⟨fun _ ↦ by positivity,?_⟩
  intro S pos size
  rw [← mul_sum, one_div,inv_mul_eq_div,le_div_iff₀ (mul_pos rp v),one_mul]
  refine (c.small kv (X:=S.image (origin o)) (card_image_le.trans size)).trans
    (sum_le_sum fun u _ ↦ ?_)
  split
  next h =>
    rw [ite_eq_left (simultaneous m A o dl db S (card_pos.mp (by omega)) u h)]
  split <;> norm_num

omit [DecidableEq V] [NeZero L] in
theorem lottery_cost (vp : 0 < Fintype.card V) (rp : 0 < ρ) :
    bill (fun _ : V ↦ 1 / (ρ * Fintype.card V)) (trial m L) = (L+d+3:ℝ)/ρ := by
  have vv : (0:ℝ) < Fintype.card V := by exact_mod_cast vp
  simp only [bill,trial_length,sum_const,card_univ,nsmul_eq_mul]
  push_cast
  field_simp

#print axioms lottery_cover

end Binary
end Cerny195
