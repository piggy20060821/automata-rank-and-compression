/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fibres132
public import Motion128

/-!
# Short loss after a fixed return word via a kernel dimension
-/

@[expose] public section

noncomputable section

namespace Cerny132

open Finset Cerny104 Cerny105 Cerny106 Cerny128 Module
open Cerny123 (act act_apply act_cat)

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {x y z : Q} {t u v w f : List A} {C I J R S T Y Z : Finset Q}
    {r i j k K q e B n : ℕ}

def flag (C : Finset Q) : Q → ℝ := fun x ↦ if x ∈ C then 1 else 0

theorem transport (δ : A → Q → Q) (C : Finset Q) (w : List A) (y : Q) :
    act δ w (flag C) y = mass δ C w y := by
  calc
    _ = ∑ x : Q, if x ∈ C then (if run δ w x = y then (1:ℝ) else 0) else 0 := by
      rw [act_apply]
      apply sum_congr rfl
      intro x _
      by_cases a : x ∈ C <;> simp [flag,a]
    _ = _ := by
      rw [sum_ite_mem,univ_inter,sum_boole]
      rfl

theorem carried (s : go δ C w = C) : act δ w (flag C) = flag C := by
  funext y
  rw [transport]
  by_cases hy : y ∈ C
  · rw [mass_single s hy]
    simp [flag,hy]
  have e : ¬0 < mass δ C w y := fun a ↦ hy (s.subset (mass_pos.mp a))
  simp [flag,hy,Nat.eq_zero_of_not_pos e]

theorem turned (s : act δ w (flag C) = flag C) : C ⊆ go δ C w := by
  intro y hy
  apply mass_pos.mp
  have a := congrFun s y
  rw [transport] at a
  by_contra h
  simp [flag,hy,Nat.eq_zero_of_not_pos h] at a

def restrictKer (δ : A → Q → Q) (t : List A) (C : Finset Q) :
    LinearMap.ker (act δ t) →ₗ[ℝ] (↥(univ \ C) → ℝ) where
  toFun u := fun x ↦ u.val x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictKer_inj (s : go δ C t = C) : Function.Injective (restrictKer δ t C) := by
  have inj := go_inj (le_of_eq (congrArg Finset.card s.symm))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v h
  have zero : act δ t v.val = 0 := v.property
  have off (x : Q) (hx : x ∉ C) : v.val x = 0 :=
    congrFun h ⟨x,mem_sdiff.mpr ⟨mem_univ x,hx⟩⟩
  apply Subtype.ext
  change v.val = 0
  funext x
  change v.val x = 0
  by_cases hx : x ∈ C
  · have e : act δ t v.val (run δ t x) = 0 := congrFun zero (run δ t x)
    rw [act_apply,sum_eq_single x] at e
    · simpa using e
    · intro z _ ne
      by_cases hz : z ∈ C
      · exact ite_eq_right (fun a ↦ ne (inj hz hx a))
      simp [off z hz]
    simp
  exact off x hx

theorem ker_bound (s : go δ C t = C) :
    finrank ℝ (LinearMap.ker (act δ t)) ≤ Fintype.card Q - C.card := by
  have k := LinearMap.finrank_le_finrank_of_injective (restrictKer_inj s)
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset (subset_univ C),card_univ] at k
  exact k

theorem before_plateau {p : Q → ℝ} (bad : ¬cloud δ p ≤ layer δ p i) :
    i ≤ finrank ℝ (layer δ p i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have e := ih (fun h ↦ bad (h.trans (along _ _ (Nat.le_succ i))))
    have f : layer δ p i < layer δ p (i+1) := by
      refine ⟨along _ _ (Nat.le_succ i),fun b ↦ bad ?_⟩
      exact (stabilizes b).trans (along _ _ (Nat.le_succ i))
    exact lt_of_le_of_lt e (Submodule.finrank_lt_finrank_of_lt f)

theorem escape_kernel (s : go δ C t = C)
    (no : ∀ u : List A, u.length ≤ Fintype.card Q - C.card + 1 → go δ C (u++t) = C)
    (w : List A) : C ⊆ go δ C (w++t) := by
  have ker : layer δ (flag C) (Fintype.card Q - C.card + 1) ≤
      LinearMap.ker (act δ t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,h,rfl⟩
    change act δ t (diff δ (flag C) u) = 0
    rw [diff,map_sub,← act_cat,carried (no u h),carried s,sub_self]
  have all : cloud δ (flag C) ≤ layer δ (flag C) (Fintype.card Q - C.card + 1) := by
    by_contra bad
    have e := (before_plateau bad).trans ((Submodule.finrank_mono ker).trans (ker_bound s))
    omega
  have k : act δ t (diff δ (flag C) w) = 0 := ker (all (member δ (flag C) w))
  rw [diff,map_sub,← act_cat,carried s] at k
  exact turned (sub_eq_zero.mp k)

end Cerny132
