/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Survivors184
public import CostRows167

/-!
# An explicit budget and its consequences for every later word
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

namespace Shade
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B : ℝ}

variable {X Y : Finset Q}

theorem cover [Nonempty Q] (sc : TransitiveAction δ) (hf : 0 ≤ f)
    (rich : ∃ x, 1 ≤ f x) (hb : 0 ≤ b) (hd : 0 < d) (long : 1 ≤ j)
    (gap : (Fintype.card Q:ℝ)*d ≤ b * mass f - Fintype.card Q)
    (steps : (Fintype.card Q:ℝ) ≤ d + j*(d/2))
    (count : 0 < k) (lg : 2 * Real.log (Fintype.card Q) ≤ (k:ℝ)) (v : List A) :
    ∃ (u : List A) (h : Q → ℝ), u.length ≤ k*(j*(Fintype.card Q-1)) ∧
      Bill δ f (k*(j*(Fintype.card Q-1))) (2*(b+d)) h ∧
      ones (out δ (u++v)) ≤ act δ v h := by
  obtain ⟨g, bg, rg⟩ := reserve sc hf rich hb hd long gap steps
  obtain ⟨u,h,t,bb,good⟩ := uniform rg bg v k
  have hk : 0 < (k:ℝ) := by exact_mod_cast count
  have a : 0 ≤ 2/(k:ℝ) := by positivity
  refine ⟨u, (2/(k:ℝ)) • h, t, ?_, ?_⟩
  · apply (bb.scale a).relax le_rfl
    rw [← mul_assoc, div_mul_cancel₀ _ hk.ne']
  · intro x
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ones]
    split_ifs with xx
    · rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith [good x xx]
    · exact mul_nonneg a (act_nonneg δ v (bb.nonneg hf) x)

theorem Bill.count (bg : Bill δ (ones X) L b g) (D : Finset Q) (hc : 0 ≤ c)
    (bound : ∀ w : List A, w.length ≤ L → ((sources δ X w D).card:ℝ) ≤ c) :
    ∑ x ∈ D, g x ≤ b * c := by
  obtain ⟨J, _, p, W, hp, bill, t, rfl⟩ := bg
  rw [count_mean]
  unfold avg
  calc
    _ ≤ ∑ i, p i * c := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (bound _ (t i)) (hp i)
    _ ≤ b*c := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right bill hc

theorem Bill.cap (bg : Bill δ (ones X) L b g) (cover' : ones Y ≤ g)
    (v : List A) (D : Finset Q) (hc : 0 ≤ c)
    (bd : ∀ w : List A, w.length ≤ L + v.length →
      (X.card:ℝ) - (go δ X w).card ≤ c) :
    ((sources δ Y v D).card:ℝ) ≤ b * (D.card + c) := by
  rw [← count_sources]
  apply le_trans (sum_le_sum (s:=D) (fun y _ ↦ act_mono δ v cover' y))
  apply (bg.shift v).count D (by positivity)
  intro w t
  have sz := go_le δ X w
  have h := Cerny167.upper_sources (δ:=δ) (X:=X) (w:=w)
    (Y:=go δ X w) (d:=X.card - (go δ X w).card) (by rfl) (by omega) D
  have incl : (D ∩ go δ X w).card ≤ D.card := card_le_card inter_subset_left
  apply le_trans (Nat.cast_le.mpr (h.trans (Nat.add_le_add_right incl _)))
  rw [Nat.cast_add, Nat.cast_sub sz]
  exact add_le_add le_rfl (bd w t)

end Shade

end Cerny184
