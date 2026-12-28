/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Prior123
public import Mathlib.Topology.Order.Lattice

/-!
# A maximizing prior and a finite set of real terminal words
-/

@[expose] public section

noncomputable section

namespace Cerny123

open Finset Cerny104 Cerny105

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t : ℝ}

structure Peak (δ : A → Q → Q) (k c : ℝ) (f : Q → ℝ) (t : ℝ) : Prop where
  nn : 0 ≤ f
  low : ∀ v, t ≤ score δ k c f v
  high : ∀ g, 0 ≤ g → ∃ v, score δ k c g v ≤ t

omit [DecidableEq Q] [Fintype Q] in
theorem earliest (δ : A → Q → Q) (v : List A) :
    ∃ w, run δ w = run δ v ∧ ∀ u, run δ u = run δ v → w.length ≤ u.length := by
  classical
  let p (n : ℕ) := ∃ w : List A, run δ w = run δ v ∧ w.length = n
  have h : ∃ i, p i := ⟨_,v,rfl,rfl⟩
  obtain ⟨w,e,d⟩ := Nat.find_spec h
  exact ⟨w,e,fun u a ↦ d.le.trans (Nat.find_min' h ⟨u,a,rfl⟩)⟩

theorem small_menu (δ : A → Q → Q) (k0 : 0 ≤ k) (c : ℝ) :
    ∃ E : Finset (List A), E.Nonempty ∧
      ∀ g v, ∃ u ∈ E, score δ k c g u ≤ score δ k c g v := by
  classical
  let D := Set.range (run δ)
  have : Finite D := Set.finite_coe_iff.mpr D.toFinite
  choose start hs using (fun z : D ↦ z.property : ∀ z : D, ∃ v, run δ v = z.val)
  choose first hf hm using (fun z : D ↦ earliest δ (start z))
  let E := (Set.finite_range first).toFinset
  have good (v : List A) : ∃ u ∈ E, run δ u = run δ v ∧ u.length ≤ v.length := by
    let z : D := ⟨_, v, rfl⟩
    have e : run δ (start z) = run δ v := hs z
    exact ⟨first z,((Set.finite_range first).mem_toFinset).mpr ⟨z,rfl⟩,(hf z).trans e,hm z _ e.symm⟩
  obtain ⟨w,m,_⟩ := good []
  refine ⟨E,⟨w,m⟩,fun g v ↦ ?_⟩
  obtain ⟨u,a,b,d⟩ := good v
  exact ⟨u,a,score_same b d k0 c g⟩

theorem continuous_score (δ : A → Q → Q) (k c : ℝ) (v : List A) :
    Continuous (fun f ↦ score δ k c f v) := by
  have one (x : Q) : Continuous (fun f ↦ act δ v f x) := by
    simp only [act_apply]
    apply continuous_finsetSum
    intro z _
    split
    · exact continuous_apply _
    exact continuous_const
  have two (x : Q) : Continuous (fun f ↦ reward (act δ v f x)) :=
    continuous_const.sub (((continuous_const.sub (one x)).max continuous_const).pow 2)
  have three : Continuous (fun f : Q → ℝ ↦ mass f) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply _
  exact (continuous_const.add (continuous_finsetSum _ fun i _ ↦ two i)).sub
    (continuous_const.mul three)

theorem clip (δ : A → Q → Q) (k : ℝ) (p : 0 ≤ c) (hf : 0 ≤ f) (v : List A) :
    score δ k c f v ≤ score δ k c (fun q ↦ min (f q) 1) v := by
  let g : Q → ℝ := fun q ↦ min (f q) 1
  have e (x : Q) : reward (act δ v f x) = reward (act δ v g x) := by
    by_cases big : ∃ y, run δ v y = x ∧ 1 ≤ f y
    · obtain ⟨y,b,l⟩ := big
      have h (r : Q → ℝ) (m : 0 ≤ r) (a : 1 ≤ r y) : 1 ≤ act δ v r x := by
        rw [act_apply]
        apply le_trans _ (single_le_sum (f:=fun z ↦ if run δ v z = x then r z else 0)
          ?_ (mem_univ y))
        · simpa only [b,↓reduceIte]
        intro z _
        split
        · exact m z
        exact le_rfl
      have nn : 0 ≤ g := fun z ↦ le_min (hf z) zero_le_one
      rw [reward_high (h f hf l),reward_high (h g nn (le_min l le_rfl))]
    push Not at big
    congr 1
    rw [act_apply,act_apply]
    apply sum_congr rfl
    intro z _
    split
    · next hz => exact (min_eq_left (big z hz).le).symm
    rfl
  have m : mass g ≤ mass f := sum_le_sum fun q _ ↦ min_le_left _ _
  change score δ k c f v ≤ score δ k c g v
  simp only [score,e]
  gcongr

theorem has_peak (δ : A → Q → Q) (k0 : 0 ≤ k) (p : 0 ≤ c) :
    ∃ f t, Peak δ k c f t := by
  classical
  obtain ⟨E,m,h⟩ := small_menu δ k0 c
  let F (v : List A) (r : Q → ℝ) := score δ k c r v
  let b (r : Q → ℝ) := E.inf' m (F · r)
  have C : Continuous b := Continuous.finset_inf'_apply (f:=F) m
    (fun i _ ↦ continuous_score δ k c i)
  have box : (Set.Icc (0 : Q → ℝ) 1).Nonempty :=
    ⟨0,le_rfl,fun _ ↦ zero_le_one⟩
  obtain ⟨f,hf,hb⟩ := isCompact_Icc.exists_isMaxOn box C.continuousOn
  refine ⟨f,b f,hf.1,fun v ↦ ?_,fun g hg ↦ ?_⟩
  · obtain ⟨u,d,l⟩ := h f v
    exact (inf'_le (F · f) d).trans l
  let g' : Q → ℝ := fun q ↦ min (g q) 1
  have b' : b g' ≤ b f := hb (a:=g') ⟨fun x ↦ le_min (hg x) zero_le_one,
    fun _ ↦ min_le_right _ _⟩
  obtain ⟨u,_,d⟩ := exists_mem_eq_inf' m (F · g')
  exact ⟨u,(clip δ k p hg u).trans (d.ge.trans b')⟩

end Cerny123
