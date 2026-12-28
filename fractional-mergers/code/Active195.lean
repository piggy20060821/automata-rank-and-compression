/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rare195

/-!
# A random word protects each prescribed state and all future continuations
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

open Cerny149 Cerny174.Events

namespace Balance

theorem keep [Fintype Q] (H : Balance δ t γ b p Y W) (i : I) (hi : 0 < p i)
    (hn : 0 ≤ h) (u : List A) :
    (1-2*h) * shrink δ (go δ (bright δ p Y h [] (W i)) (W i)) u ≤ γ*u.length := by
  have st : Stable δ p (fun j ↦ go δ (Y j) (W i)) γ := H.after i hi
  refine stable_mass H.law hn st ?_ u
  intro y hy
  obtain ⟨x,l,rfl⟩ := mem_go.mp hy
  have e := (mem_filter.mp l).2
  rw [occupancy δ H.law,List.nil_append] at e
  linarith only [e]

theorem margin_avg (H : Balance δ t γ b p Y W) (tp : 0 ≤ t) (a : List A) :
    avg p (fun i ↦ margin δ t γ b p Y (a ++ W i)) ≤ γ*a.length := by
  have nn := H.law.mono (fun i ↦ shrink_nn δ (Y i) a)
  have dn := H.law.mono (fun i ↦ H.debit_nn (go δ (Y i) a))
  rw [H.law.constant] at nn dn
  linarith only [mul_nonneg tp nn,dn,H.movement a]

theorem retain [Fintype Q] (H : Balance δ t γ b p Y W)
    (a w : List A) (x : Q) (sm : h < 1) (hx : x ∈ bright δ p Y h a w) :
    run δ w x ∈ out δ (a++w) := by
  have e := (mem_filter.mp hx).2
  rw [occupancy δ H.law] at e
  by_contra d
  have zero (i : I) : ones (go δ (Y i) (a++w)) (run δ w x) = 0 := by
    have k : go δ (Y i) (a++w) ⊆ out δ (a++w) := go_mono δ (subset_univ _) _
    simp [ones,mt (@k (run δ w x)) d]
  simp only [hit,zero,H.law.constant,sub_zero] at e
  exact sm.not_ge e

end Balance

#print axioms Balance.keep
#print axioms Balance.retain

end Play

end Cerny195
