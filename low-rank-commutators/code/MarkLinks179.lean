/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkBinary179

/-!
# Marker probabilities are bounded by unconditional terminal errors
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ : Law A} {x y : Q}

theorem raw_mean (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A) (y : Q) :
    μ (fun u ↦ error δ (u++v) (ones P) y) = error δ v (raw δ P μ) y := by
  simp only [error,act_cat,eval_sub,h.fixed]
  rw [eval_act]
  rfl

theorem misses_range (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A)
    (y : Q) : 0 ≤ misses δ P μ v y ∧ misses δ P μ v y ≤ 1 := by
  refine ⟨h.gen.nn fun _ ↦ (bad_range _).1, ?_⟩
  exact (h.gen.mono (k:=fun u ↦ bad (error δ (u++v) (ones P) y))
    (l:=fun _ ↦ 1) fun _ ↦ (bad_range _).2).trans (h.fixed 1).le

theorem lack_bad (hl : -1 ≤ r) : lack r ≤ bad r := by
  unfold lack bad
  split
  next h => rw [h]; norm_num
  exact max_le (by linarith) zero_le_one

theorem no_more (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (v : List A)
    (x y : Q) : tagged δ P μ v y lack x ≤ misses δ P μ v y ∧
      tagged δ P μ v y excess x ≤ misses δ P μ v y + error δ v (raw δ P μ) y := by
  have each (u : List A) : lack (error δ (u++v) (ones P) y) ≤
      bad (error δ (u++v) (ones P) y) := by
    apply lack_bad
    rw [error]
    linarith only [show 0 ≤ act δ (u++v) (ones P) y from act_nonneg _ _ (ones_nonneg P) y]
  have clip (u : List A) : ones (go δ P u) x ≤ 1 := by
    rw [ones]; split <;> norm_num
  constructor
  · apply h.gen.mono
    intro u
    exact (mul_le_of_le_one_left (lack_nn _) (clip u)).trans (each u)
  rw [← raw_mean δ P h v y,misses,← eval_add]
  apply h.gen.mono
  intro u
  apply (mul_le_of_le_one_left (excess_nn _) (clip u)).trans
  linarith only [signed_parts (error δ (u++v) (ones P) y),each u]

theorem read_valid (h : Prob μ) (lo : ρ ≤ raw δ P μ x) (ep : 0 ≤ ε)
    (ce : 2*ε ≤ 1) (near : error δ v (raw δ P μ) y ≤ 2*ε) :
    (reading δ P μ v y x).Valid ρ ε := by
  have hi := (misses_range δ P h v y).2
  obtain ⟨a,b⟩ := no_more δ P h v x y
  refine ⟨lo,tagged_nn δ P h.gen v y excess_nn x,tagged_nn δ P h.gen v y lack_nn x,
    ?_,?_,?_,?_⟩ <;> simp only [reading] <;> linarith only [a,b,ep,ce,near,hi]

theorem reference_low (h : Prob μ) (lo : ρ ≤ raw δ P μ x) (rp : 0 < ρ)
    (small : 8*ε ≤ ρ^2) (near : error δ v (raw δ P μ) y ≤ 2*ε)
    (good : misses δ P μ v y ≤ ρ^2/4) : (reading δ P μ v y x).signed ≤ ρ/2 := by
  have b := (no_more δ P h v x y).2
  have q : 0 ≤ tagged δ P μ v y lack x := tagged_nn δ P h.gen v y lack_nn x
  have f := rp.trans_le lo
  simp only [Reading.signed,reading,Reading.pos,Reading.neg,← sub_div]
  apply (div_le_iff₀ f).mpr
  linarith only [small,near,good,b,q,mul_le_mul_of_nonneg_left lo rp.le]

#print axioms read_valid
#print axioms reference_low

end Cerny179.Mark
