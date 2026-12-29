/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
-/
module

public import ThirdAll157
public import Trace114

/-!
# From partial rank reduction to an attainable target

We charge only the ranks above the target.  The suffix bound is an exact
binomial difference and includes the cases of skipped ranks and an empty suffix.
-/

@[expose] public section
noncomputable section
namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny114
universe u₁ u₂
variable {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {r k d n : ℕ}

def volume (d : ℕ) := (d+2).choose 3
def suffixCost (d k : ℕ) := volume d - volume (d-k)

theorem finish_exact (possible : ∃ v, (out δ v).card ≤ r) (pr : 0 < r)
    (bound : r+k ≤ Fintype.card Q) (X : Finset Q) (size : X.card ≤ r+k) :
    ∃ u : List A, u.length ≤ suffixCost (Fintype.card Q-r) k ∧ (go δ X u).card ≤ r := by
  let n := Fintype.card Q
  induction k generalizing X with
  | zero =>
    exact ⟨[], by simp, (go_le ..).trans (by omega)⟩
  | succ k ih =>
    let b := n-r-k.succ
    have le : r+k ≤ Fintype.card Q := by omega
    have step : suffixCost (n-r) k + (b+2).choose 2 = suffixCost (n-r) k.succ := by
      have id : n-r-k = b+1 := by unfold b n; omega
      have eq : volume (n-r-k) = (b+2).choose 2 + volume b := by
        rw [id, volume, volume]
        exact Nat.choose_succ_succ (b+2) 2
      have lt : volume (n-r-k) ≤ volume (n-r) :=
        Nat.choose_le_choose _ (Nat.add_le_add_right (Nat.sub_le ..) _)
      change volume (n-r) - volume (n-r-k) + (b+2).choose 2 = volume (n-r) - volume b
      omega
    by_cases small : X.card ≤ r+k
    · obtain ⟨u,c,h⟩ := ih le X small
      exact ⟨u, c.trans (by rw [← step]; exact Nat.le_add_right ..), h⟩
    obtain ⟨v,hv⟩ := possible
    have drop : (go δ X v).card < X.card :=
      lt_of_le_of_lt ((card_le_card (go_sub δ X v)).trans hv) (by omega)
    obtain ⟨w,loss,_,_,trail⟩ := trail_exists (δ:=δ) (X:=X) ⟨v,drop⟩
    have cost := trail.standard (by omega)
    rw [show Fintype.card Q-X.card = b by unfold b n;omega] at cost
    obtain ⟨u,c,h⟩ := ih le (go δ X w) (by omega)
    refine ⟨w++u,?_,by rwa [go_append]⟩
    rw [List.length_append,← step,Nat.add_comm]
    exact Nat.add_le_add c cost

theorem six_volume (d : ℕ) : 6 * volume d = d*(d+1)*(d+2) := by
  change Nat.factorial 3 * (d+2).choose 3 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.add_sub_cancel,
    show d+2-1=d+1 by omega, Nat.sub_zero]
  ring

theorem cost_poly (d k : ℕ) (h : 3*k+2 ≤ d) :
    162 * suffixCost d k + 78*d + 80 ≤ 19*d^3 + 21*d^2 := by
  let x := d-k
  have hx : 2*d+2 ≤ 3*x := by unfold x; omega
  have h1 : 2*d+5 ≤ 3*(x+1) := by omega
  have h2 : 2*d+8 ≤ 3*(x+2) := by omega
  have mul := Nat.mul_le_mul (Nat.mul_le_mul hx h1) h2
  have lo : volume x ≤ volume d :=
    Nat.choose_le_choose _ (Nat.add_le_add_right (Nat.sub_le ..) _)
  have sub : suffixCost d k + volume x = volume d := Nat.sub_add_cancel lo
  linarith only [mul,sub,six_volume d,six_volume x]

theorem cost_all (d : ℕ) :
    162 * suffixCost d ((d-2)/3) ≤ 19*d^3 + 21*d^2 := by
  by_cases h : d < 2
  · simp [show d-2=0 by omega,suffixCost]
  have := cost_poly d ((d-2)/3) (by omega)
  omega

theorem target_cubic (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → ∀ r : ℕ, (∃ v, (out δ v).card ≤ r) →
      ∃ w : List A, (out δ w).card ≤ r ∧
        162*s*w.length ≤ 162*Fintype.card Q^3 +
          s*(19*(Fintype.card Q-r)^3+21*(Fintype.card Q-r)^2) := by
  obtain ⟨N,ng,h⟩ := target_third.{u₁,u₂} s ps
  refine ⟨N,ng,?_⟩
  intro Q A _ _ δ big r possible
  let n := Fintype.card Q
  by_cases high : n ≤ r
  · exact ⟨[],(card_le_univ _).trans high, by simp⟩
  have pr : 0 < r := by
    obtain ⟨v,z⟩ := possible
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
    exact (card_pos.mpr ⟨_,run_mem (mem_univ x) δ v⟩).trans_le z
  obtain ⟨w,c,a⟩ := h δ big r possible
  let k := (n-r-2)/3
  obtain ⟨u,len,outcome⟩ := finish_exact (k:=k) possible pr (by unfold k n;omega) (out δ w) a
  refine ⟨w++u,by rwa [out_append],?_⟩
  have pay := (Nat.mul_le_mul_left 162 len).trans (cost_all (n-r))
  rw [List.length_append]
  change s*w.length ≤ n^3 at c
  change 162*s*(w.length+u.length) ≤ 162*n^3+s*(19*(n-r)^3+21*(n-r)^2)
  linarith only [c, Nat.mul_le_mul_left s pay]

theorem uniform_cubic (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → ∀ r : ℕ, (∃ v, (out δ v).card ≤ r) →
      ∃ w : List A, (out δ w).card ≤ r ∧
        162*s*w.length ≤ (19*s+162)*Fintype.card Q^3 := by
  obtain ⟨N,ng,h⟩ := target_cubic.{u₁,u₂} s ps
  refine ⟨N,ng,?_⟩
  intro Q A _ _ δ big r possible
  obtain ⟨w,z,c⟩ := h δ big r possible
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  have pr : 0 < r := (card_pos.mpr ⟨_,run_mem (mem_univ x) δ w⟩).trans_le z
  let d := Fintype.card Q-r
  have l : d+1 ≤ Fintype.card Q := by unfold d; omega
  have cost : 19*d^3+21*d^2 ≤ 19*Fintype.card Q^3 := by
    linarith only [Nat.pow_le_pow_left l 3, Nat.zero_le d, Nat.zero_le (d^2)]
  refine ⟨w,z,?_⟩
  unfold d at cost
  linarith only [c, Nat.mul_le_mul_left s cost]

/-- Componentwise refinement. Below one third only the actual remaining
ranks are charged, and the suffix is empty when the target is high. -/
theorem connected_finish (s : ℕ) (ps : 0 < s) :
    ∃ N : ℕ, s ≤ N ∧ ∀ {Q : Type u₁} {A : Type u₂} [Fintype Q] [DecidableEq Q]
      (δ : A → Q → Q), N ≤ Fintype.card Q → TransitiveAction δ →
      ∀ r : ℕ, (∃ v, (out δ v).card ≤ r) →
      ∃ w : List A, (out δ w).card ≤ r ∧
        s*w.length ≤ Fintype.card Q^3 +
          s*suffixCost (Fintype.card Q-r) (Fintype.card Q/3-r) := by
  obtain ⟨N,ng,h⟩ := connected_third.{u₁,u₂} ps
  refine ⟨N,ng,?_⟩
  intro Q A _ _ δ big sc r possible
  let n := Fintype.card Q
  by_cases high : n ≤ r
  · exact ⟨[],(card_le_univ _).trans high, by simp⟩
  obtain ⟨v,hv⟩ := possible
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  have pr : 0 < r := (card_pos.mpr ⟨_,run_mem (mem_univ x) δ v⟩).trans_le hv
  obtain ⟨w,c,a⟩ := h δ big sc v
  obtain ⟨u,len,outcome⟩ := finish_exact (k:=Fintype.card Q/3-r) (δ:=δ) ⟨v,hv⟩ pr
    (by unfold n at high;omega) (out δ w) (by omega)
  refine ⟨w++u,by rwa [out_append],?_⟩
  rw [List.length_append,Nat.mul_add]
  exact Nat.add_le_add c (Nat.mul_le_mul_left s len)

#print axioms connected_finish
#print axioms finish_exact
#print axioms target_cubic
#print axioms uniform_cubic
end Cerny157
