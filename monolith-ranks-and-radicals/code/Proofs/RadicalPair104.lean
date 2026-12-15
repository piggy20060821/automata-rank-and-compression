/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import IdealPair104
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Passing from the Jacobson radical to a pair in a finite monoid
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Sandwich

variable {P R : Type*} [Monoid P] [Ring R]

/-- Descend one step in the nilpotence index by the linear term of a power. -/
lemma descend [IsAddTorsionFree R] {c e : R} (ee : e*e=e) (ec : e*c=c) (ce : c*e=c)
    {i j : ℕ} (hj : j ≠ 0) (rep : c^(i+1) = c^(i+j+1))
    (k : ℕ) (hn : (c-e)^(k+2) = 0) : (c-e)^(k+1) = 0 := by
  let x := c-e
  have ex : e*x = x := by simp [x,mul_sub,ec,ee]
  have exk : e*x^(k+1) = x^(k+1) := by rw [pow_succ',← mul_assoc,ex]
  have cx1 : c*x^k = e*x^k + x^(k+1) := by
    rw [pow_succ']
    have h : x * x^k = c*x^k - e*x^k := sub_mul _ _ _
    rw [h,add_sub_cancel]
  have cx2 : c*x^(k+1) = x^(k+1) := by
    have hh : c*x^(k+1) - e*x^(k+1) = 0 := by
      rw [← sub_mul]
      rw [pow_succ'] at hn
      exact hn
    exact (sub_eq_zero.mp hh).trans exk
  have linear (n : ℕ) : c^(n+1) * x^k = e * x^k + (n+1) • x^(k+1) := by
    induction n with
    | zero => simpa using cx1
    | succ n ih =>
      rw [pow_succ' c (n+1),mul_assoc,ih,mul_add,← mul_assoc,ce,
        mul_smul_comm,cx2,cx1,add_assoc]
      congr 1
      rw [succ_nsmul _ (n+1),add_comm]
  have h := (linear i).symm.trans ((congrArg (· * x^k) rep).trans (linear (i+j)))
  rw [show i+j+1=i+1+j from by omega,add_nsmul _ (i+1) j,← add_assoc] at h
  have hz : j • x^(k+1) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  exact (nsmul_eq_zero_iff_right hj).mp hz

lemma in_corner [IsAddTorsionFree R] {c e : R} (ee : e*e=e) (ec : e*c=c) (ce : c*e=c)
    {i j : ℕ} (hj : j ≠ 0) (rep : c^(i+1) = c^(i+j+1))
    (hn : IsNilpotent (c-e)) : e = c := by
  have down (k : ℕ) : (c-e)^(k+1) = 0 → e = c := by
    induction k with
    | zero =>
      intro hk
      rw [pow_one] at hk
      exact (sub_eq_zero.mp hk).symm
    | succ k ih => exact fun hk ↦ ih (descend ee ec ce hj rep k hk)
  obtain ⟨k,hk⟩ := hn
  apply down k
  rw [pow_succ,hk,zero_mul]

variable [Finite P] [IsAddTorsionFree R] [IsArtinianRing R]

def radicalTest (ρ : P →* R) (faithful : Function.Injective ρ) : Test P where
  r a b := ρ a - ρ b ∈ Ring.jacobson R
  symm := by
    intro a b h
    simpa only [neg_sub] using (Ring.jacobson R).neg_mem h
  cut := by
    intro a b h x y
    simpa only [mul_sub,sub_mul,map_mul] using
      (Ring.jacobson R).mul_mem_right (ρ y) ((Ring.jacobson R).mul_mem_left (ρ x) h)
  corner := by
    intro e c ee ec ce h
    have nil : IsNilpotent (ρ c - ρ e) := by
      have hm : ρ c - ρ e ∈ Ring.jacobson R := by
        simpa only [neg_sub] using (Ring.jacobson R).neg_mem h
      obtain ⟨m,hm'⟩ := IsSemiprimaryRing.isNilpotent (R := R)
      have hh := Ideal.pow_mem_pow hm m
      rw [hm'] at hh
      exact ⟨m,hh⟩
    obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ c ^ (n+1))
    have pp : ∃ l k : ℕ, k ≠ 0 ∧ c^(l+1) = c^(l+k+1) := by
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hlt
        exact ⟨i,k+1,Nat.succ_ne_zero k,he⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hlt
      exact ⟨j,k+1,Nat.succ_ne_zero k,he.symm⟩
    obtain ⟨l,k,hk,rep⟩ := pp
    apply faithful
    exact in_corner (by rw [← map_mul,ee]) (by rw [← map_mul,ec]) (by rw [← map_mul,ce])
      (i := l) hk (by rw [← map_pow,← map_pow,rep]) nil

theorem radical_collision (ρ : P →* R) (faithful : Function.Injective ρ)
    (h : ∃ a b, a ≠ b ∧ ρ a - ρ b ∈ Ring.jacobson R) :
    ∃ U : Set P, TwoSided U ∧ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧
      ρ a - ρ b ∈ Ring.jacobson R ∧ ((∀ y ∈ U, y*a = y*b) ∨ (∀ y ∈ U, a*y = b*y)) :=
  one_side (radicalTest ρ faithful) h

#print axioms radical_collision

end Sandwich

end Cerny104

