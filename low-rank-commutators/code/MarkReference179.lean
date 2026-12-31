/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkPackets179

/-!
# Recovery of all chosen reference operations from the scalar probability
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

variable {μ G : Law A} {σ : ℝ} {U : Q → List A} {y : Q}

def reference (U : Q → List A) := batch (fun _ : Q ↦ (Fintype.card Q:ℝ)⁻¹) U

omit [DecidableEq Q] in
theorem ref_bounded (np : 0 < (Fintype.card Q:ℝ)) (lim : ∀ x, ((U x).length:ℝ) ≤ L)
    (lp : 0 ≤ L) : Bounded (reference U) L 1 := by
  refine bounded_batch (fun _ ↦ (inv_pos.mpr np).le) ?_ lim lp
  rw [sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel₀ np.ne']

theorem ref_screen (np : 0 < (Fintype.card Q:ℝ)) (h : Prob μ) (gen : Generated G)
    (sp : 0 < σ) (tp : 0 < τ) (center : misses δ P G v y ≤ ε)
    (el : 0 ≤ ε) (cap : k ≤ ε^2)
    (cheap : reference U (fun a ↦ bill δ P G (post μ a) v y σ τ) < k) :
    ∀ x, misses δ P (post μ (U x)) v y ≤ 2*ε := by
  let B := fun a ↦ bill δ P G (post μ a) v y σ τ
  intro x
  by_contra! bad
  have pos (z : Q) : 0 ≤ (Fintype.card Q:ℝ)⁻¹ * B (U z) :=
    mul_nonneg (inv_pos.mpr np).le (bill_nn δ P gen (h.gen.post _) v y sp tp)
  have high : ε ≤ misses δ P (post μ (U x)) v y - misses δ P G v y := by
    linarith only [bad,center]
  have b := (bill_error δ P gen (h.gen.post (U x)) v y sp tp).1
  have t := mul_le_mul_of_nonneg_left b (inv_pos.mpr np).le
  rw [inv_mul_cancel_left₀ np.ne'] at t
  rw [reference,batch_val] at cheap
  exact not_lt_of_ge (((cap.trans (pow_le_pow_left₀ el high 2)).trans t).trans
    (single_le_sum (s:=univ) (fun z _ ↦ pos z) (mem_univ x))) cheap

#print axioms ref_screen

end Cerny179.Mark
