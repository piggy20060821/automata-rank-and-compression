/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinResidual180

/-!
# A deleted mark requires enough other active labels to force a real rank drop
-/

@[expose] public section

noncomputable section

namespace Cerny180.Twin

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny179.Priced
variable {a q : Q} {Y₀ : Finset Q} {z₀ : List A} {τ γ α R J W : ℝ} {l M₀ r₀ k : ℕ}

structure Deleted (δ : A → Q → Q) (b : A) (v : List A) (y i j : Q) : Prop where
  labels : Paired δ b i j
  erase : ∃ t, run δ (t++v) i = y ∧
    ∀ z ∈ periodicPts (δ b), run δ (t++v) z ≠ y

structure Routed (δ : A → Q → Q) (b : A) (v : List A) (y i : Q)
    (g : Q → ℝ) (X e : ℝ) : Prop where
  nn : 0 ≤ g
  px : 0 < X
  pe : 0 ≤ e
  high : X ≤ g i
  cap : ∀ z, act δ (sweep δ b) g z ≤ X+e
  test : ∀ w : List A, w.length ≤ Fintype.card Q →
    |reading g (tap (δ b) (atCut δ (w++v) y) 0)| ≤ e

theorem Routed.atom (h : Routed δ b v y i g X e) (lost : Deleted δ b v y i j)
    (z : Q) (hz : z ∈ opposite δ b i) : g z ≤ 4*e := by
  obtain ⟨t,yes,dark⟩ := lost.erase
  obtain ⟨w,lw,no⟩ := no_partner yes dark z
  let f (z : Q) := g z/X
  have nn : 0 ≤ f := fun _ ↦ div_nonneg (h.nn _) h.px.le
  have cap : ∑ z ∈ opposite δ b i, f z ≤ 1+2*e/X := by
    unfold f
    rw [← sum_div,div_le_iff₀ h.px,add_mul,div_mul_cancel₀ _ h.px.ne']
    apply (merged_cap h.nn h.cap (fun _ a ↦ lost.labels.other a)).trans
    linarith only [h.pe]
  have pe := div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.pe) h.px.le
  have small : f z ≤ 2*(2*e/X) := le_of_not_gt fun large ↦
    no (one_side nn pe cap (signed_cut _ _ _ _ _) (lost.labels.signed _ _)
      (scaled_side h.nn h.px h.high h.cap (h.test w lw)) hz large)
  unfold f at small
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right h.px] at small
  linarith only [small]

theorem Routed.matter (h : Routed δ b v y i g X e) (lost : Deleted δ b v y i j) :
    X ≤ (∑ z ∈ opposite δ b i, g z)+2*e := by
  obtain ⟨t,yes,dark⟩ := lost.erase
  have diff : ∃ u, ¬ (run δ (u++v) i = y ↔ run δ (u++v) (ret (δ b) i) = y) :=
    ⟨t,fun a ↦ dark _ (ret_periodic _ _) (a.mp yes)⟩
  obtain ⟨w,lw,split⟩ := short_test δ v y
    ⟨run δ t i,by rwa [run_cat,comp_apply] at yes⟩ diff
  have signal : tap (δ b) (atCut δ (w++v) y) 0 i ≠ 0 := by
    by_cases a : run δ (w++v) i = y <;>
      by_cases c : run δ (w++v) (ret (δ b) i) = y <;>
        norm_num [a,c] at split <;> norm_num [tap,atCut,a,c]
  have nn : 0 ≤ fun z ↦ g z/X := fun _ ↦ div_nonneg (h.nn _) h.px.le
  have p := side_start nn (signed_cut _ _ _ _ _) signal
    (scaled_side h.nn h.px h.high h.cap (h.test w lw))
  have q := p.trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun z _ _ ↦ nn z))
  rw [← sum_div,le_div_iff₀ h.px,sub_mul,div_mul_cancel₀ _ h.px.ne'] at q
  linarith only [q]

theorem Routed.drop (h : Routed δ b v y i g X e) (lost : Deleted δ b v y i j)
    (supp : ∀ z ∉ S,g z = 0) :
    X ≤ (6+4*((S.card:ℝ)-(go δ S (sweep δ b)).card))*e := by
  have sub : ∑ z ∈ opposite δ b i ∩ S,g z = ∑ z ∈ opposite δ b i,g z := by
    apply sum_subset inter_subset_left
    intro z hz miss
    exact supp z (fun yes ↦ miss (mem_inter.mpr ⟨hz,yes⟩))
  have low := h.matter lost
  rw [← sub] at low
  have high : (∑ z ∈ opposite δ b i ∩ S,g z) ≤
      ∑ _z ∈ opposite δ b i ∩ S,4*e :=
    sum_le_sum fun z hz ↦ h.atom lost z (mem_inter.mp hz).1
  rw [sum_const,nsmul_eq_mul] at high
  linarith only [low,high,mul_le_mul_of_nonneg_right (lost.labels.cost S) h.pe]

#print axioms Routed.atom
#print axioms Routed.matter
#print axioms Routed.drop

end Cerny180.Twin
