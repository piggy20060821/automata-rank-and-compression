/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Layer166
public import Scores166

/-!
# Total weight of the adaptive experiment, without conditioning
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

theorem fee_mono {e r : ℕ} (i : e ≤ k) (j : r ≤ t) : fee V e r ≤ fee V k t := by
  unfold fee
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ j) le_rfl)
    (Nat.mul_le_mul (by omega) j)

theorem single_charge (σ : Plan m V) (l : List (Step m)) (a : List (Fin m)) (x : Fin m) :
    mass l (x::a) σ ≤ mass l a σ + 16*(if reject σ l a.toFinset x then mass l a σ else 0) := by
  simp only [mass,weight,union_empty,ticket]
  split <;> omega

theorem batch (a : List (Fin m)) (hv : 0 < V) (hm : m = V*V)
    (cost : 16 * fee V k t ≤ m) (la : a.length ≤ k) (hl : l.length ≤ t) :
    (∑ x, ∑ σ : Plan m V, mass l (x::a) σ) ≤ 2*m*(∑ σ : Plan m V, mass l a σ) := by
  have e := sum_rejected (mass_visible l a) hv hm
  have f : 16 * fee V a.toFinset.card l.length ≤ m :=
    (Nat.mul_le_mul_left _ (fee_mono (a.toFinset_card_le.trans la) hl)).trans cost
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) (fun σ _ ↦
    sum_le_sum (s:=univ) (fun x _ ↦ single_charge (V:=V) σ l a x))).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
    Fintype.card_fin,← mul_sum]
  have g := (Nat.mul_le_mul_left 16 e).trans
    (show 16 * (fee V a.toFinset.card l.length * (∑ σ : Plan m V, mass l a σ)) ≤
      m * (∑ σ : Plan m V, mass l a σ) by
        rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ f)
  rw [Nat.mul_assoc 2 m]
  omega

theorem total_weight (hv : 0 < V) (hm : m = V*V)
    (cost : 16 * fee V k t ≤ m) (j : n ≤ k) (hl : l.length ≤ t) :
    (∑ a ∈ layer (Fin m) n, ∑ σ : Plan m V, mass l a σ) ≤
      (2*m)^n * Fintype.card (Plan m V) := by
  induction n with
  | zero => simp [layer,mass,weight]
  | succ n ih =>
    rw [layer_step]
    apply (sum_le_sum (s:=layer (Fin m) n) (fun a g ↦ batch a hv hm cost
      ((layer_mem.mp g).le.trans (by omega)) hl)).trans
    rw [← mul_sum,pow_succ',Nat.mul_assoc (2*m)]
    exact Nat.mul_le_mul_left _ (ih (by omega))

def charge (V : ℕ) (l : List (Step m)) (a : List (Fin m)) (σ : Plan m V) :=
  mass l a σ + mass l a.reverse σ

theorem all_charges (hv : 0 < V) (hm : m = V*V) (cost : 16 * fee V k t ≤ m)
    (hl : l.length ≤ t) :
    (∑ a ∈ layer (Fin m) k, ∑ σ : Plan m V, charge V l a σ) ≤
      2*((2*m)^k * Fintype.card (Plan m V)) := by
  simp only [charge,sum_add_distrib]
  rw [layer_flip k (fun a ↦ ∑ σ : Plan m V, mass l a σ),← two_mul]
  exact Nat.mul_le_mul_left 2 (total_weight hv hm cost le_rfl hl)

#print axioms all_charges

end Cerny166
