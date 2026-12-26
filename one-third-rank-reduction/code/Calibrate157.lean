/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Shape157

/-!
# Explicit calibration of the two clocks and sparse matching test
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Size

open Finset Cerny149 Cerny156.Rigid Cerny156.Crossing
variable {n m k l i j r h e b c y a d z s t u v g U K R P V ρ : ℕ}

set_option maxHeartbeats 500000 in
theorem ledger_exists (pρ : 0 < ρ) (pz : 0 < z) (ak : a = 256*z)
    (da : d = a*a) (en : 5*d ≤ n) (py : 0 < y) (yn : y ≤ n)
    (low : 2 < gain d * y) (rate : 2*d*y ≤ t) (pt : 0 < t) (nt : t ≤ n)
    (uk : u = frameBudget ρ (64*ρ) 3)
    (vc : v = (3*(64*ρ)+2)*u) (large : d*v*(d*v) ≤ n) :
    ∃ z₀ : Ledger n (n^2/z) ρ (u*n) (n^2/t), n^2/t ≤ z₀.M := by
  let r := blocks n a
  let e := blocks n d
  let L := n^2/z
  let P := n^2/t
  let M := L - 4*(n*e)
  have pa : 0 < a := by omega
  have ad : a ≤ d := by rw [da]; exact Nat.le_mul_of_pos_left _ pa
  have pd : 0 < d := by omega
  have dn : d ≤ n := by omega
  have pn : 0 < n := by omega
  have pr : 0 < r := blocks_pos ..
  have pe : 0 < e := blocks_pos ..
  have er : e ≤ r := Nat.succ_le_succ (Nat.div_le_div_left ad pa)
  have dt : d ≤ t := by
    have := Nat.le_mul_of_pos_right (2*d) py
    omega
  have pm : P ≤ n*e := by
    apply (Nat.div_le_div_left dt pd).trans
    apply (Nat.div_le_iff_le_mul_add_pred pd).mpr
    have q : n ≤ e*d := by rw [Nat.mul_comm]; exact (lower pd).le
    have c := Nat.mul_le_mul_left n q
    rw [← Nat.mul_assoc, ← sq, Nat.mul_comm (n*e)] at c
    exact c.trans (Nat.le_add_right ..)
  have bound : P+n+n*e+4*r*(3*n)+(16*(n*r)+a*(40*(n*e))) ≤ L :=
    time_budget (ad.trans dn) (da ▸ dn) rfl (by unfold e; rw [da]) pm pz ak
  have reach := ready_time er bound
  have room : 4*(n*e) ≤ L := (Nat.le_add_left ..).trans reach
  have mm : P ≤ M := Nat.le_sub_of_add_le reach
  have mm' : M + 4*(n*e) ≤ L := (Nat.sub_add_cancel room).le
  have uf : 60 ≤ u := by rw [uk]; exact frameBudget.lo ρ (64*ρ) 3
  have vf : 4 ≤ d*v := by
    have vu : u ≤ v := by rw [vc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.le_mul_of_pos_left v pd
    omega
  have vs : d*v ≤ n :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < d*v)).trans large
  refine ⟨⟨64*ρ,blocks n (d*v),M,4*r,r,a,16*(n*r),40*(n*e),n*e,blocks n y,
    d,e,32*(n*e),pρ,le_rfl,logarithm (by omega) vf large,?_,?_,?_,
    blocks_pos ..,pd,?_,thin py low yn,bill pn pr,?_,by omega,?_,bound,
    width pe,?_⟩,mm⟩
  · rw [uk,mark_eq]
  · exact graph_time pd vc rfl vs en pm mm'
  · exact frame_bill pd py rate (inferior pt nt)
  · rw [Nat.mul_comm]; exact (lower pd).le
  · exact (lower pa).trans_le (Nat.mul_le_mul_left _ (Nat.le_succ r))
  · have b := Nat.mul_le_mul_left n er
    rw [show 4*r*(3*n) = 12*(n*r) by ring]
    unfold P at pm
    omega
  change n*e + (n*e + 32*(n*e)) + L ≤ 40*(n*e)+M
  unfold M;omega

#print axioms ledger_exists

end Size

end Cerny157
