/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AlmostSlope177

/-!
# A budget slope with one first-window error
-/

@[expose] public section

noncomputable section

namespace Cerny177.Short

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny173.Scale Cerny176.Traces
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w : List A} {c x b E : ℝ} {a i j k d h m n r K L U V W T B : ℕ}

variable [Nonempty Q]

theorem scale_rank (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (narrow : 300*(best δ U - best δ B) ≤ best δ B)
    (sum : T = 2*U+2*n^2) (tv : T ≤ V) (vb : V ≤ B) :
    B * gap δ B U V ≤ 4*((V:ℝ)+3*U+2*(n:ℝ)^2)*gap δ B U B +
      2*B * gap δ B U T := by
  let L := 3*U+2*n^2
  have ut : U ≤ T := by omega
  have uv := ut.trans tv
  have pn : 0 < n := nq.symm ▸ Fintype.card_pos
  have vl : 0 < V+L := by unfold L; positivity
  have pos := gap_nn δ B (uv.trans vb)
  have endcap := gap_small δ (le_refl U) (le_refl B) narrow
  have early := gap_nn δ B ut
  have doubled := scale_error (s := fun i ↦ curve (gap δ B U i)) vb vl early
    (pos.trans (curve_low _))
    (fun w vw wb ↦ by
      apply curve_mono (gap_nn δ B (uv.trans vw))
      linarith only [gap_add δ B U w B,gap_nn δ B wb])
    (fun w vw wind ↦ by
      let j := 2*w+L
      have wj : w ≤ j := by unfold j;omega
      have step := gap_step sc ut (tv.trans vw) wj wind
        (show 2*U+2*(Fintype.card Q)^2 ≤ T by rw [←nq,sum])
        (show 2*w+3*U+2*(Fintype.card Q)^2 ≤ j by rw [←nq];unfold j L;omega)
      refine curve_step (gap_nn δ B (uv.trans vw)) ?_
        (gap_small δ (le_refl U) wind narrow) early ?_
      · linarith only [gap_add δ B U w j,gap_nn δ B wj]
      · linarith only [gap_add δ B U w j,gap_add δ B U T w,step])
  have bound := mul_le_mul_of_nonneg_left (curve_high pos endcap)
    (show 0 ≤ 2*((V:ℝ)+L) by positivity)
  have start := mul_le_mul_of_nonneg_left (curve_low (gap δ B U V))
    (show 0 ≤ (B:ℝ) by positivity)
  unfold L at doubled bound
  push_cast at doubled bound
  linarith only [doubled,bound,start]

/-- Budget slope with no log-log ramp. The additional term is twice
the rank drop on the first short comparison. -/
theorem slope_with_error (sc : TransitiveAction δ) (nq : n = Fintype.card Q)
    (narrow : 300*(best δ U - best δ B) ≤ best δ B)
    (sum : T = 2*U+2*n^2) (tv : T ≤ V) (vb : V ≤ B) :
    (B:ℝ) * ((best δ U:ℝ)-best δ V) ≤
      4*((V:ℝ)+3*U+2*(n:ℝ)^2) * ((best δ U:ℝ)-best δ B) +
      2*B * ((best δ U:ℝ)-best δ T) := by
  have price := scale_rank sc nq narrow sum tv vb
  have pb : 0 < (best δ B:ℝ) := Nat.cast_pos.mpr (best_pos ..)
  unfold gap at price
  field_simp at price
  linarith only [price]

#print axioms slope_with_error

end Cerny177.Short
