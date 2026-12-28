/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import SmallFailure

/-!
# Sufficient inequalities for binary witnesses at any large order
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {a b ρ q γ : ℝ} {M k n d L B j : ℕ}

theorem fixed_suff (sz : Shape n M d L B k) (qp : 0 < q) (qs : q < 1)
    (rp : 0 < ρ) (ru : ρ < (1-q)^k)
    (sparse : risk M L j q < 1/2)
    (dense : (M:ℝ)^k * Real.exp (-(((1-q)^k-ρ)^2/(4*(k:ℝ)^2))*M) < 1/2) :
    Witness n k (ratio L d j ρ) := by
  have coin : Coin (1-q) := ⟨sub_nonneg.mpr qs.le,sub_le_self _ qp.le⟩
  apply sz.gap coin rp (by rw [sub_sub_cancel]; exact sparse)
  intro V _ _ f card row
  have ep := sub_pos.mpr ru
  have up := (sub_le_self _ rp.le).trans (pow_le_one₀ (n:=k) coin.nn coin.up)
  have h := fixed_fail coin row (by have := sz.atLeast; omega : 1 ≤ k) ep up
  rw [card,sub_sub_cancel] at h
  exact h.trans dense.le

def holeRate (γ : ℝ) (k : ℕ) : ℝ := γ/k

theorem holeRate_ok (gp : 0 < γ) (gs : γ < 1) (hk : 2 ≤ k) :
    0 < holeRate γ k ∧ holeRate γ k ≤ γ ∧ holeRate γ k < 1 := by
  have one : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have up := div_le_self gp.le one
  exact ⟨div_pos gp (by linarith only [one]),up,up.trans_lt gs⟩

theorem moving_suff (sz : Shape n M d L B k) (gp : 0 < γ) (gs : γ < 1/2)
    (sparse : risk M L j (holeRate γ k) < 1/2) :
    Witness n k (ratio L d j (1-2*γ)) := by
  have hk := sz.atLeast
  obtain ⟨qp,_,qs⟩ := holeRate_ok gp (by linarith only [gs]) hk
  have coin : Coin (1-holeRate γ k) := ⟨sub_nonneg.mpr qs.le,sub_le_self _ qp.le⟩
  apply sz.gap coin (by linarith only [gs]) (by rw [sub_sub_cancel]; exact sparse)
  intro V _ _ f card row
  have vp : 0 < Fintype.card V := by have := sz.large; omega
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h := growing_fail coin (sub_lt_self _ qp) vp row k
  rw [sub_sub_cancel,show 2*(k:ℝ)*holeRate γ k = 2*γ by unfold holeRate; field_simp] at h
  exact h

theorem moving_sequence {K J : ℕ → ℕ} (ha : 0 < a) (au : a < 1) (gap : b < a)
    (gp : 0 < γ) (gs : γ < 1/2) (small : Slow (fun n ↦ (J n:ℝ)))
    (sizes : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n:ℝ) ≤ (n:ℝ)^a)
    (rate : ∀ᶠ n in atTop, (J n:ℝ)*(-log (holeRate γ (K n))) ≤ b*log n) :
    ∀ᶠ n in atTop, Witness n (K n) (ratio (delay n) (width n) (J n) (1-2*γ)) := by
  filter_upwards [full_shape ha au,small_risk ha au gap small,sizes,rate] with n fit risk h e
  exact moving_suff (fit.2 (K n) h.1 h.2) gp gs
    (risk _ (holeRate_ok gp (by linarith only [gs]) h.1).1 e)

end Limit
end Cerny195
