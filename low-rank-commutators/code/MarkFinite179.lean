/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkAll179
public import MarkNoise179

/-!
# Finite integer-visit estimate for simultaneous insertions of linear cost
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

variable {μ : Law A} {σ e : ℝ}

omit [Fintype Q] [DecidableEq Q] in
theorem discard (P : Finset Q) (X Y Z : Q → ℝ) (ep : 0 < ε) (kp : 0 < k)
    (px : ∀ y, 0 ≤ X y) (py : ∀ y, 0 ≤ Y y) (pz : ∀ y, 0 ≤ Z y)
    (bx : ∑ y ∈ P, X y ≤ B) (by₀ : ∑ y ∈ P, Y y ≤ B) (bz : ∑ y ∈ P, Z y ≤ D) :
    ∃ E ⊆ P, (E.card:ℝ)*(ε*k) ≤ 2*B*k + D*ε ∧
      ∀ y ∈ P, y ∉ E → X y < ε ∧ Y y < ε ∧ Z y < k := by
  let f := fun y ↦ k*X y + k*Y y + ε*Z y
  let E := P.filter (fun y ↦ ε*k ≤ f y)
  have pos (y : Q) : 0 ≤ f y := add_nonneg (add_nonneg (mul_nonneg kp.le (px y))
    (mul_nonneg kp.le (py y))) (mul_nonneg ep.le (pz y))
  have sub : E ⊆ P := filter_subset .. 
  refine ⟨E,sub,?_,?_⟩
  · have low := sum_le_sum (s:=E) fun _ h ↦ (mem_filter.mp h).2
    have up := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun y _ _ ↦ pos y)
    rw [sum_const,nsmul_eq_mul] at low
    apply (low.trans up).trans
    simp only [f,sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left bx kp.le,mul_le_mul_of_nonneg_left by₀ kp.le,
      mul_le_mul_of_nonneg_left bz ep.le]
  intro y m out
  have lo : f y < ε*k := lt_of_not_ge fun e ↦ out (mem_filter.mpr ⟨m,e⟩)
  have a := mul_nonneg kp.le (px y)
  have b := mul_nonneg kp.le (py y)
  have c := mul_nonneg ep.le (pz y)
  unfold f at lo
  exact ⟨lt_of_mul_lt_mul_left (by linarith only [lo,b,c]) kp.le,
    lt_of_mul_lt_mul_left (by linarith only [lo,a,c]) kp.le,
    lt_of_mul_lt_mul_left (by linarith only [lo,a,b]) ep.le⟩

/-- The exceptional count and the time of both the true history and terminal are explicit.
No strong-connectivity or alphabet condition occurs in this implication. -/
theorem visits (guard : Hard δ P γ) (ph : P = out δ p)
    (np : 0 < (Fintype.card Q:ℝ)) (gp : 0 < γ) (lp : 0 < L)
    (pd : (p.length:ℝ) ≤ d) (ld : 5*L ≤ d)
    (scale : Scale (Fintype.card Q) σ τ ρ ε e k) :
    ∃ (μ : Law A) (w : List A) (E : Finset Q), Prob μ ∧ cost μ ≤ d ∧
      (w.length:ℝ) ≤ 2*d+p.length ∧ E ⊆ P ∧
      (E.card:ℝ)*(ε*k) ≤ 22*γ*d*k + 162*(Fintype.card Q:ℝ)*γ*L*ε ∧
      ∀ y ∈ P, y ∉ E → Calm δ P μ (w++p) y ε ∧
        ∀ a : List A, (a.length:ℝ) ≤ L → Steady δ P μ (w++p) y ρ ε e a := by
  obtain ⟨S,ne,lim,rep⟩ := reps δ lp.le
  obtain ⟨μ,η,G,s,w,h,c,b,t,frame,cert,fees⟩ :=
    choose_terminal guard ph np gp lp pd ld scale ne lim
  have ep := scale.ep.trans_le scale.small
  obtain ⟨E,sub,size,ok⟩ := discard P (noise δ P μ (w++p)) (noise δ P G (w++p))
    (fun y ↦ charge δ P μ η G s (w++p) y σ τ)
    ep scale.kp (noise_nn δ P h _) (noise_nn δ P frame.prob _)
    (fun y ↦ charge_nn δ P frame _ y scale.sp scale.tp)
    (noise_total guard ph h gp.le pd c t)
    (noise_total guard ph frame.prob gp.le pd b t) fees
  refine ⟨μ,w,E,h,c,t,sub,by linarith only [size],?_⟩
  intro y m out
  obtain ⟨a,z,cheap⟩ := ok y m out
  have h₀ := noise_calm h a.le
  exact ⟨h₀,cert.every frame rep scale h₀ (noise_calm frame.prob z.le) cheap⟩

#print axioms visits

end Cerny179.Mark
