/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RawFloor184

/-!
# Paying for a prescribed early frame and independent short corrections
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}

variable {r z : List A}

/-- Use an arbitrary comparison law. The real image can change during the
construction. Its continuations do not have a fixed projection cost. -/
theorem delivery [Nonempty Q] (sc : TransitiveAction δ) (nx : X.Nonempty)
    (hard : Cerny174.Events.Hard δ X γ) (hg : 0 ≤ γ) (ht : 0 ≤ θ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (len : Fintype.card Q - 1 ≤ L)
    (cmp : Spread δ (ones (out δ r) - b • ones X) L d)
    (kk : Real.log (Fintype.card Q) < (k:ℝ))
    (level : a*(k*(b+d)) ≤ (k:ℝ)-Real.log (Fintype.card Q)) :
    ∃ (u v : List A), u.length ≤ k*(r.length+L) ∧
      (θ-γ)*v.length ≤ γ*((k*(r.length+L):ℕ):ℝ) ∧
      Flat δ (out δ (u++v)) a θ := by
  obtain ⟨x,hx⟩ := nx
  have top : ∃ y, 1 ≤ ones X y := ⟨x,by simp [ones,hx]⟩
  obtain ⟨g, bg, rg⟩ := Shade.reserve_from sc (ones_nonneg X) top hb len cmp
  obtain ⟨u,h,t,bb,good⟩ := Shade.uniform rg bg [] k
  simp only [List.append_nil,act_nil] at good
  let c := (k:ℝ) - Real.log (Fintype.card Q)
  have pc : 0 < c := sub_pos.mpr kk
  have cov : ones (out δ u) ≤ c⁻¹ • h := by
    intro y
    rw [Pi.smul_apply, smul_eq_mul, ones]
    split_ifs with m
    · rw [← div_eq_inv_mul, one_le_div pc]
      exact good y m
    · exact mul_nonneg (inv_nonneg.mpr pc.le) (bb.nonneg (ones_nonneg X) y)
  have fee : a * (c⁻¹ * ((k:ℝ)*(b+d))) ≤ 1 := by
    rw [← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ pc, one_mul]
    exact level
  have rn : (out δ u).Nonempty := ⟨run δ u x,run_mem (mem_univ _) ..⟩
  obtain ⟨v,fv,hv⟩ := from_bill ha ha' ht hg hard cov rn (bb.scale (inv_nonneg.mpr pc.le)) fee
  exact ⟨u,v,t,fv,by rw [out_append]; exact hv⟩

theorem concentrate [Nonempty Q] (sc : TransitiveAction δ) (nx : X.Nonempty)
    (hard : Cerny174.Events.Hard δ X γ) (hg : 0 ≤ γ) (ht : 0 ≤ θ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hd : 0 < d) (long : 1 ≤ j)
    (gap : (Fintype.card Q:ℝ)*d ≤ b * X.card - (out δ r).card)
    (steps : ((out δ r).card:ℝ) ≤ d + j*(d/2))
    (kk : Real.log (Fintype.card Q) < (k:ℝ))
    (level : a*(k*(b+d)) ≤ (k:ℝ)-Real.log (Fintype.card Q)) :
    ∃ (u v : List A), u.length ≤ k*(r.length+j*(Fintype.card Q-1)) ∧
      (θ-γ)*v.length ≤ γ*((k*(r.length+j*(Fintype.card Q-1)):ℕ):ℝ) ∧
      Flat δ (out δ (u++v)) a θ := by
  have cmp := mixing sc (smul_nonneg hb (ones_nonneg X)) (ones_nonneg (out δ r))
    hd le_rfl (k:=j) (by rwa [mass_smul, mass_ones, mass_ones]) (by rwa [mass_ones])
  exact delivery sc nx hard hg ht ha ha' hb (Nat.le_mul_of_pos_left _ long) cmp kk level

end Fill

end Cerny184
