/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Row173

/-!
# An attaining word below the truncated harmonic rate
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

/-- Number of unordered distinct pairs. -/
def pairs (n : ℕ) : ℕ := n * (n-1) / 2

omit [Fintype Q] in
theorem rate_short (hr : Rate δ X h) (hn : 0 ≤ h) (hd : #(go δ X w) < #X) :
    h ≤ w.length := by
  have hl : (1:ℝ) ≤ lost δ X w :=
    by exact_mod_cast Nat.succ_le_of_lt (lost_pos.mpr hd)
  exact (le_mul_of_one_le_right hn hl).trans (hr w)

theorem upper_nonneg (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : 0 ≤ c) : 0 ≤ G := by
  have hr : Rate δ (out δ v) 0 := by intro w; simp
  simpa using rate_bound_general hu hv le_rfl hr le_rfl hc

theorem rate_step (hu : Upper δ #(out δ v) c G) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) (hx : #(out δ v) < #X) :
    ∃ w, #(go δ X w) < #X ∧ (w.length : ℝ) ≤
      min (pairs (Fintype.card Q) : ℝ) (G / ((#X - #(out δ v) : ℕ) : ℝ)) * lost δ X w := by
  have can := possible_drop (δ := δ) ⟨v,le_rfl⟩ hx
  obtain ⟨w,hw,hd⟩ := cheap can
  obtain ⟨h,hn,hr,u,hu',he⟩ := best_rate can
  have hB : h ≤ pairs (Fintype.card Q) :=
    (rate_short hr hn hd).trans (Nat.cast_le.mpr hw)
  have hb := rate_bound_general hu hv hx.le hr hn (hB.trans hc)
  have hp : 0 < ((#X - #(out δ v) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.sub_pos_of_lt hx
  refine ⟨u,hu',?_⟩
  rw [← he]
  exact mul_le_mul_of_nonneg_right (le_min hB ((le_div_iff₀ hp).mpr hb)) (by positivity)

end Cerny173
