/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Convert123

/-!
# Selecting the mass penalty by one joint extremum
-/

@[expose] public section

noncomputable section

namespace Cerny124

open Finset Cerny104 Cerny105 Cerny123

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

def trial (δ : A → Q → Q) (k R : ℝ) (p : ℝ × (Q → ℝ)) (w : List A) : ℝ :=
  score δ k (p.1^3) p.2 w + 3*R*p.1^2

theorem trial_eq (δ : A → Q → Q) (k R : ℝ) (p : ℝ × (Q → ℝ)) (w : List A) :
    trial δ k R p w = score δ k 0 p.2 w + (3*R*p.1^2 - 2*p.1^3*mass p.2) := by
  simp only [trial,score]
  ring

theorem continuous_trial (δ : A → Q → Q) (k R : ℝ) (w : List A) :
    Continuous (fun p ↦ trial δ k R p w) := by
  simp only [trial_eq]
  have y : Continuous (fun p : ℝ × (Q → ℝ) ↦ mass p.2) :=
    continuous_finsetSum _ fun q _ ↦ (continuous_apply q).comp continuous_snd
  exact ((continuous_score δ k 0 w).comp continuous_snd).add
    ((continuous_const.mul (continuous_fst.pow 2)).sub
      ((continuous_const.mul (continuous_fst.pow 3)).mul y))

structure Top (δ : A → Q → Q) (k R s t : ℝ) (f : Q → ℝ) : Prop where
  range : s ∈ Set.Icc (0:ℝ) 1
  nn : 0 ≤ f
  low : ∀ v, t ≤ trial δ k R (s,f) v
  high : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ g, 0 ≤ g → ∃ v, trial δ k R (z,g) v ≤ t

theorem top_exists (δ : A → Q → Q) (k0 : 0 ≤ k) (R : ℝ) :
    ∃ s t f, Top δ k R s t f := by
  classical
  obtain ⟨E,m,h⟩ := small_menu δ k0 0
  let F (w : List A) (q : ℝ × (Q → ℝ)) := trial δ k R q w
  let C (p : ℝ × (Q → ℝ)) := E.inf' m (F · p)
  have L : Continuous C := Continuous.finset_inf'_apply (f:=F) m
    fun w _ ↦ continuous_trial δ k R w
  let D := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:Q → ℝ) 1
  have dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have ne : D.Nonempty :=
    ⟨(0,0),⟨le_rfl,zero_le_one⟩,le_rfl,fun _ ↦ zero_le_one⟩
  obtain ⟨⟨s,f⟩,q,maximal⟩ := dc.exists_isMaxOn ne L.continuousOn
  refine ⟨s,C (s,f),f,q.1,q.2.1,fun v ↦ ?_,fun z rz g hg ↦ ?_⟩
  · obtain ⟨u,m',l⟩ := h f v
    apply le_trans (inf'_le (F · (s,f)) m')
    unfold F
    rw [trial_eq,trial_eq]
    exact add_le_add_left l _
  let g' : Q → ℝ := fun x ↦ min (g x) 1
  have a : C (z,g') ≤ C (s,f) :=
    maximal (a:=(z,g')) ⟨rz,fun x ↦ le_min (hg x) zero_le_one,fun _ ↦ min_le_right _ _⟩
  obtain ⟨u,_,d⟩ := exists_mem_eq_inf' m (F · (z,g'))
  exact ⟨u,(add_le_add_left (clip δ k (pow_nonneg rz.1 3) hg u) _).trans (d.ge.trans a)⟩

theorem Top.peak (H : Top δ k R s t f) : Peak δ k (s^3) f (t-3*R*s^2) where
  nn := H.nn
  low v := sub_le_iff_le_add.mpr (H.low v)
  high g l := by
    obtain ⟨v,h⟩ := H.high _ H.range g l
    exact ⟨v,le_sub_iff_add_le.mpr h⟩

open Filter Topology

theorem room (nonneg : 0 ≤ s) (lt : s < 1) (pos : 0 ≤ M) (h : s*M < R) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, 3*R*s^2 - 2*s^3*M < 3*R*z^2 - 2*z^3*M := by
  have e : ∀ᶠ z : ℝ in 𝓝 s, z*M < R :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const h
  have p : ∀ᶠ z : ℝ in 𝓝[>] s, s < z := self_mem_nhdsWithin
  obtain ⟨z,⟨zs,zm⟩,zl⟩ :=
    ((p.and (e.filter_mono nhdsWithin_le_nhds)).and
      ((eventually_lt_nhds lt).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨z,⟨nonneg.trans zs.le,zl.le⟩,?_⟩
  have a := sub_pos.mpr (pow_lt_pow_left₀ zs nonneg (by decide : (2:ℕ) ≠ 0))
  have z0 := nonneg.trans zs.le
  have b : 0 ≤ M*(z-s)^2*(z+2*s) := by positivity
  linarith [mul_pos a (sub_pos.mpr zm)]

theorem Top.large (H : Top δ k R s t f) (v0 : Peak δ k 0 g (3*R)) (R0 : 0 < R) :
    R ≤ s*mass f := by
  have z : 0 ≤ mass g := sum_nonneg fun x _ ↦ v0.nn _
  obtain ⟨x,xm,xe⟩ := room (s:=0) le_rfl zero_lt_one z (by simpa using R0)
  obtain ⟨u,y⟩ := H.high _ xm g v0.nn
  rw [trial_eq] at y
  have high : 3*R < t := by
    change score δ k 0 g u + (3*R*x^2-2*x^3*mass g) ≤ t at y
    linarith [v0.low u]
  have ne : s < 1 := by
    rcases H.range.2.lt_or_eq with a|a
    · exact a
    subst s
    have o := (H.peak.low []).trans (score_nil H.nn δ k _)
    linarith
  by_contra! fail
  have p : 0 ≤ mass f := sum_nonneg fun x _ ↦ H.nn _
  obtain ⟨b,hb,gain⟩ := room H.range.1 ne p fail
  obtain ⟨v,hv⟩ := H.high _ hb f H.nn
  have l := H.low v
  rw [trial_eq] at hv l
  exact gain.not_ge (le_of_add_le_add_left (hv.trans l))

theorem penalty (δ : A → Q → Q) (k0 : 0 ≤ k) (v : List A)
    (unit : k * ((Fintype.card Q).choose 2 : ℕ) ≤ 1) :
    ∃ f c t w, Peak δ k c f t ∧ 0 ≤ c ∧ (out δ w).card ≤ (out δ v).card ∧
      (k*w.length)^3 ≤ 27*c*(mass f)^3 := by
  obtain ⟨g,T,P⟩ := has_peak δ k0 (le_refl (0:ℝ))
  obtain ⟨u,l⟩ := P.high 1 (fun _ ↦ zero_le_one)
  rw [score_one] at l
  obtain ⟨w,r,d⟩ := continue_rank δ u v
  have bound : k*w.length ≤ T := by
    have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr d) k0
    rw [Nat.cast_add,Nat.cast_mul] at e
    have a := mul_le_mul_of_nonneg_right unit
      (Nat.cast_nonneg (α:=ℝ) (mobile δ u ∩ out δ u).card)
    linarith
  by_cases p : 0 < T
  · let R := T/3
    have h : T = 3*R := by unfold R; ring
    rw [h] at P
    obtain ⟨s,t,f,H⟩ := top_exists δ k0 R
    have a := H.large P (by linarith)
    refine ⟨f,s^3,_,w,H.peak,pow_nonneg H.range.1 _,r,?_⟩
    have q : k*w.length ≤ 3*s*mass f := by linarith
    apply le_trans (pow_le_pow_left₀ (by positivity) q 3)
    exact le_of_eq (by ring)
  refine ⟨g,0,T,w,P,le_rfl,r,?_⟩
  have z : 0 ≤ k*w.length := by positivity
  rw [show k*w.length = 0 by linarith]
  norm_num

#print axioms penalty

end Cerny124
