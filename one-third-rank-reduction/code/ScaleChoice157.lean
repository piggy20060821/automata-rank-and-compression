/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Calibrate157

/-!
# Uniform parameter selection for arbitrarily small quadratic price increments
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Size

open Finset Cerny149 Cerny156.Rigid Cerny156.Crossing
variable {n m k l i j r h e b c y a d z s t u v g U K R P V ρ : ℕ}

private theorem assemble (ps : 1 ≤ s) (ts : s ≤ t) (ut : 1+u ≤ t)
    (big : boost s s ≤ n) (late : Cerny153.limitN t ≤ n)
    (high : (1+u)*t ≤ n)
    (L : Ledger n (n^2/boost s s) ρ (u*n) (n^2/t))
    (ok : n^2/t ≤ L.M) :
    Nonempty (Scale n s t (4*(n^2/s)) ρ (u*n) (n^2/t)) := by
  have pt := ps.trans ts
  have less : n^2/boost s s ≤ n^2/s := Nat.div_le_div_left (boost_up ps ps) ps
  have l := boost_up pt pt
  have d := Nat.div_le_div_left (a:=n^2) ts ps
  have marks : n+u*n = (1+u)*n := by rw [Nat.add_mul,one_mul]
  refine ⟨⟨L,ok,ps,big,ts,late,?_,?_,le_rfl,by omega,?_⟩⟩
  · rw [marks]
    exact Nat.mul_le_mul_right _ (ut.trans l)
  · rw [marks]
    apply (Nat.le_div_iff_mul_le pt).mpr
    rw [sq,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ high
  have b := L.time.trans less
  unfold graphBudget at b
  omega

/-- The density 1/ρ and allowed fraction 4/s are independent. -/
theorem scale (ps : 1 ≤ s) (pρ : 0 < ρ) :
    ∃ N : ℕ, s ≤ N ∧ ∀ n ≥ N,
      ∃ t U P : ℕ, Nonempty (Scale n s t (4*(n^2/s)) ρ U P) := by
  let z := boost s s
  let a := 256*z
  let d := a*a
  let u := frameBudget ρ (64*ρ) 3
  let v := (3*(64*ρ)+2)*u
  have pz : 0 < z := ps.trans (boost_up ps ps)
  have pd : 0 < d := by unfold d a; positivity
  obtain ⟨y,py,small⟩ := tune pd
  let t := 2*d*y+(1+u)+s
  have rate : 2*d*y ≤ t := by unfold t; omega
  have ut : 1+u ≤ t := by unfold t; omega
  have ts : s ≤ t := by unfold t; omega
  let N := s+z+5*d+y+(d*v)*(d*v)+Cerny153.limitN t+(1+u)*t
  refine ⟨N,by unfold N;omega,?_⟩
  intro n big
  unfold N at big
  have high : (1+u)*t ≤ n := (Nat.le_add_left ..).trans big
  have nt : t ≤ n := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+u)).trans high
  obtain ⟨L,ok⟩ := ledger_exists pρ pz (a:=a) rfl (d:=d) rfl (n:=n)
    (by omega) py (by omega) small rate (ps.trans ts) nt (u:=u) rfl (v:=v) rfl (by omega)
  exact ⟨t,u*n,n^2/t,assemble ps ts ut (show z ≤ n by omega) (by omega) high L ok⟩

#print axioms scale

end Size

end Cerny157
