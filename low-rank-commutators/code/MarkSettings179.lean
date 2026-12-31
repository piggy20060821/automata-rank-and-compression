/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkFinite179

/-!
# Finite selection of all accuracy and price parameters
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

variable {T σ R F J : ℝ}

/-- Choices independent of the number of states. -/
structure Setup (M F B T σ τ ρ ε : ℝ) : Prop where
  tp : 0 < T
  sp : 0 < σ
  ap : 0 < τ
  rp : 0 < ρ
  ep : 0 < ε
  eps : 4*ε ≤ B
  wide : 8*ρ ≤ B^2
  danger : 648*M*F ≤ B*T
  first : 8*σ*T ≤ B
  range : ε ≤ σ/2
  low : 2*ε ≤ 1
  dose : 16*ε ≤ ρ*τ
  ready : 8*ε ≤ ρ^2
  affine : 128*τ*T ≤ ρ^3

structure Threshold (M F B T τ ρ ε J : ℝ) : Prop where
  unit : 1 ≤ J
  horizon : 5*F ≤ J
  cap : 8 ≤ J*ρ*τ
  scalar : B ≤ J*ε^2
  ref : T ≤ J*ε^2
  base : 176*M ≤ J*ε*B
  time : 10 ≤ J*B

theorem setup (mp : 0 < M) (fp : 0 < F) (bp : 0 < B) :
    ∃ T σ τ ρ ε, Setup M F B T σ τ ρ ε := by
  let T := 648*M*F/B
  have tp : 0 < T := by unfold T; positivity
  let σ := B/(8*T)
  let ρ := B^2/8
  let τ := ρ^3/(128*T)
  have sp : 0 < σ := by unfold σ; positivity
  have rp : 0 < ρ := by unfold ρ; positivity
  have ap : 0 < τ := by unfold τ; positivity
  let ε := min (B/4) (min (σ/2) (min (1/2) (min (ρ*τ/16) (ρ^2/8))))
  have ep : 0 < ε := by unfold ε; positivity
  have lim : ε ≤ min (B/4) (min (σ/2) (min (1/2) (min (ρ*τ/16) (ρ^2/8)))) := le_rfl
  simp only [le_min_iff] at lim
  obtain ⟨a,b,c,d,e⟩ := lim
  refine ⟨T,σ,τ,ρ,ε,tp,sp,ap,rp,ep,by linarith only [a],?_,?_,?_,b,by linarith only [c],
    by linarith only [d],by linarith only [e],?_⟩
  · unfold ρ; linarith
  · unfold T; rw [mul_div_cancel₀ _ bp.ne']
  · unfold σ; field_simp; linarith
  unfold τ
  field_simp
  linarith

theorem Setup.threshold (z : Setup M F B T σ τ ρ ε) (bp : 0 < B) :
    ∃ j : ℕ, Threshold M F B T τ ρ ε j := by
  have p := z.rp
  have a := z.ap
  have e := z.ep
  obtain ⟨j,h⟩ := exists_nat_gt
    (max 1 (max (5*F) (max (8/(ρ*τ))
      (max (B/ε^2) (max (T/ε^2) (max (176*M/(ε*B)) (10/B)))))))
  simp only [max_lt_iff] at h
  obtain ⟨u,f,c,l,r,b,t⟩ := h
  refine ⟨j,u.le,f.le,?_,(div_le_iff₀ (by positivity)).mp l.le,
    (div_le_iff₀ (by positivity)).mp r.le,?_,(div_le_iff₀ bp).mp t.le⟩
  · rw [mul_assoc]
    exact (div_le_iff₀ (by positivity)).mp c.le
  rw [mul_assoc]
  exact (div_le_iff₀ (by positivity)).mp b.le

#print axioms Setup.threshold

end Cerny179.Mark
