/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Ramp173

/-!
# The rate of rank loss on an interval
-/

@[expose] public section

noncomputable section

namespace Cerny173.Scale

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {R X : Finset Q} {p z : List A} {n k L e c U V W T d a : ℕ}
    {ρ γ : ℝ}

variable {B : ℕ}

private def potential (x : ℝ) : ℝ := x*(1+34*x)

private theorem double {x b : ℝ} (xp : 0 ≤ x) (bp : 0 ≤ b) (small : b ≤ 1/100)
    (step : x ≤ b+34*b^2) : 2*potential x ≤ potential (x+b) := by
  have u : x ≤ 2*b := by nlinarith only [step,bp,mul_le_mul_of_nonneg_left small bp]
  unfold potential
  nlinarith only [step,mul_le_mul_of_nonneg_left u xp]

private theorem double_bill {s : ℕ → ℝ} (hv : V ≤ B) (vl : 0 < V+L)
    (pos : ∀ w, V ≤ w → w ≤ B → 0 ≤ s w)
    (cap : ∀ w, V ≤ w → w ≤ B → s w ≤ s B)
    (step : ∀ w, V ≤ w → 2*w+L ≤ B → 2*s w ≤ s (2*w+L)) :
    B*s V ≤ 2*((V:ℝ)+L)*s B := by
  suffices ∀ i w : ℕ, V ≤ w → w ≤ B → B-w ≤ i → B*s w ≤ 2*((w:ℝ)+L)*s B by
    exact this B V le_rfl hv (Nat.sub_le ..)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro w vw wb lim
    by_cases wind : 2*w+L ≤ B
    · have sub : B-(2*w+L) < i := by omega
      have n := ih (B-(2*w+L)) sub (2*w+L) (by omega) wind le_rfl
      push_cast at n
      linarith only [n,mul_le_mul_of_nonneg_left (step w vw wind)
        (show 0 ≤ (B:ℝ) by positivity)]
    have size : (B:ℝ) ≤ 2*((w:ℝ)+L) := by exact_mod_cast (show B ≤ 2*(w+L) by omega)
    exact mul_le_mul size (cap w vw wb) (pos w vw wb) (by positivity)

private theorem scaled [Nonempty Q] (sc : TransitiveAction δ)
    (nq : n = Fintype.card Q) (lim : n ≤ 2^(2^k:ℕ))
    (narrow : 300*(best δ a - best δ B) ≤ best δ B)
    (hu : ramp n a (k+1) ≤ U) (uv : U ≤ V) (vb : V ≤ B) :
    B*gap δ B U V ≤ 4*((V:ℝ)+(3*U+2*(n:ℝ)^2))*gap δ B U B := by
  let L := 3*U+2*n^2
  have pn : 0 < n := nq.symm ▸ Fintype.card_pos
  have au : a ≤ U := (ramp_mono n a (Nat.zero_le (k+1))).trans hu
  have vl : 0 < V+L := by unfold L; positivity
  have b0 := gap_nn δ B (uv.trans vb)
  have b1 := gap_small δ au (le_refl B) narrow
  have g := double_bill (s:=fun i ↦ potential (gap δ B U i)) vb vl
    (fun w vw _ ↦ by
      have h := gap_nn δ B (uv.trans vw)
      unfold potential
      positivity)
    (fun w vw wb ↦ by
      have h := gap_nn δ B (uv.trans vw)
      have q := gap_nn δ B wb
      rw [← gap_add δ B U w B]
      unfold potential
      nlinarith only [h,q,mul_nonneg h q,sq_nonneg (gap δ B w B)])
    (fun w vw wind ↦ by
      let j := 2*w+L
      have wj : w ≤ j := by unfold j; omega
      have step := improve sc nq lim narrow hu (uv.trans vw)
        (show 2*w+3*U+2*n^2 ≤ j by unfold j L; omega) wind
      rw [← gap_add δ B U w j]
      exact double (gap_nn δ B (uv.trans vw)) (gap_nn δ B wj)
        (gap_small δ ((au.trans uv).trans vw) wind narrow) step)
  have h : gap δ B U V ≤ potential (gap δ B U V) := by
    unfold potential
    nlinarith only [sq_nonneg (gap δ B U V)]
  have hh : potential (gap δ B U B) ≤ 2*gap δ B U B := by
    unfold potential
    nlinarith only [b0,mul_le_mul_of_nonneg_left b1 b0]
  have z := (mul_le_mul_of_nonneg_left h (show 0 ≤ (B:ℝ) by positivity)).trans
    (g.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  unfold L at z
  push_cast at z
  linarith only [z]

/-- After the early ramp, rank loss compares to the actual total drop
on the rest of the interval, with an explicit additive price buffer. -/
theorem slope [Nonempty Q] (sc : TransitiveAction δ)
    (nq : n = Fintype.card Q) (lim : n ≤ 2^(2^k:ℕ))
    (narrow : 300*(best δ a - best δ B) ≤ best δ B)
    (hu : ramp n a (k+1) ≤ U) (uv : U ≤ V) (vb : V ≤ B) :
    B * (best δ U - best δ V) ≤ 4*(V+(3*U+2*n^2)) * (best δ U - best δ B) := by
  have h := scaled sc nq lim narrow hu uv vb
  have pb : 0 < (best δ B:ℝ) := Nat.cast_pos.mpr (best_pos ..)
  unfold gap at h
  field_simp at h
  have z : (B:ℝ) * ((best δ U:ℝ) - best δ V) ≤
      4*((V:ℝ)+(3*U+2*(n:ℝ)^2)) * ((best δ U:ℝ) - best δ B) := by linarith only [h]
  rw [← Nat.cast_sub (best_anti δ uv),← Nat.cast_sub (best_anti δ (uv.trans vb))] at z
  exact_mod_cast z

#print axioms slope

/-- One actual word works simultaneously for all budgeted insertions
on either side. Every copy of it used in an insertion is charged. -/
theorem stable_window [Nonempty Q] (sc : TransitiveAction δ)
    (nq : n = Fintype.card Q) (lim : n ≤ 2^(2^k:ℕ))
    (narrow : 300*(best δ a - best δ B) ≤ best δ B)
    (hu : 2^(k+1)*(a+2*n^2) ≤ U+2*n^2) :
    ∃ p : List A, p.length ≤ U ∧ (out δ p).card = best δ U ∧
      ∀ l r : List A, U+l.length+r.length ≤ B →
        B * ((out δ p).card - (out δ (l++p++r)).card) ≤
          4*(l.length+r.length+4*U+2*n^2) * (best δ U - best δ B) := by
  obtain ⟨p,hp,h⟩ := best_attain δ U
  refine ⟨p,hp,h,fun l r hw ↦ ?_⟩
  have h₀ := ramp_length n a (k+1)
  have v : ramp n a (k+1) ≤ U := by omega
  have low : best δ (U+l.length+r.length) ≤ (out δ (l++p++r)).card :=
    best_le δ (by simp only [List.length_append]; omega)
  have s := slope sc nq lim narrow v
    (show U ≤ U+l.length+r.length by omega) hw
  rw [show U+l.length+r.length+(3*U+2*n^2)=l.length+r.length+4*U+2*n^2
    by omega] at s
  exact (Nat.mul_le_mul_left B (show (out δ p).card - (out δ (l++p++r)).card ≤
    best δ U - best δ (U+l.length+r.length) by omega)).trans s

#print axioms stable_window

end Cerny173.Scale
