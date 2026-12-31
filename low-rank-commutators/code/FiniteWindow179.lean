/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CommonSet179
public import PriceFocus179

/-!
# Uniform exact satisfaction of finite coefficient inequalities on bounded supports
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

/-- For a finite family of continuous losses on a compact set, there is a
single precision sufficient to decide feasibility of every subsystem. -/
theorem finite_losses {I U : Type*} [Fintype I] [TopologicalSpace U] [CompactSpace U]
    (loss : I → U → ℝ) (cont : ∀ i, Continuous (loss i)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g : U, ∃ h : U, ∀ i, loss i g ≤ ρ → loss i h ≤ 0 := by
  let cover (s : Finset I) : Set ℝ := {r | ∃ g : U, ∀ i ∈ s, loss i g ≤ r}
  have closed (s : Finset I) : IsClosed (cover s) := by
    let B : Set (ℝ × U) := ⋂ i ∈ s, {p | loss i p.2 ≤ p.1}
    have cl : IsClosed B := isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_le ((cont i).comp continuous_snd) continuous_fst
    have eq : cover s = Prod.fst '' B := by
      ext x
      constructor
      · rintro ⟨g,hg⟩
        exact ⟨(x,g),Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr (fun hi ↦ hg i hi),rfl⟩
      rintro ⟨⟨r,g⟩,h,rfl⟩
      exact ⟨g,fun i hi ↦ Set.mem_iInter.mp (Set.mem_iInter.mp h i) hi⟩
    rw [eq]
    exact isClosedMap_fst_of_compactSpace B cl
  let safe (s : Finset I) : Set ℝ := if 0 ∈ cover s then Set.univ else (cover s)ᶜ
  have op : IsOpen (⋂ s, safe s) := isOpen_iInter_of_finite fun s ↦ by
    unfold safe
    split
    · exact isOpen_univ
    exact (closed s).isOpen_compl
  have good : (0:ℝ) ∈ ⋂ s, safe s := by
    apply Set.mem_iInter.mpr
    intro s
    unfold safe
    split
    · exact Set.mem_univ _
    exact ‹0 ∉ cover s›
  obtain ⟨r,rp,ball⟩ := Metric.isOpen_iff.mp op 0 good
  have chosen : r/2 ∈ ⋂ s, safe s := ball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0 < r/2)]
    linarith)
  refine ⟨r/2,by positivity,fun g ↦ ?_⟩
  let s := univ.filter fun i ↦ loss i g ≤ r/2
  have live : r/2 ∈ cover s := ⟨g,fun i hi ↦ (mem_filter.mp hi).2⟩
  have h0 : 0 ∈ cover s := by
    by_contra bad
    have q := Set.mem_iInter.mp chosen s
    change r/2 ∈ (if 0 ∈ cover s then Set.univ else (cover s)ᶜ) at q
    rw [ite_eq_right bad] at q
    exact q live
  obtain ⟨h,hh⟩ := h0
  exact ⟨h,fun i hi ↦ hh i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

abbrev Box (m : ℕ) := Fin m → Set.Icc (0:ℝ) 2

def Precise (m : ℕ) (Λ : Finset ℝ) (ρ : ℝ) :=
  ∀ g : Box m, ∃ h : Box m, ∀ (D : Fin m → ℝ), (∀ i, D i ∈ Λ) → ∀ c ∈ Λ,
    (∑ i, (g i).val * D i) ≤ c+ρ → (∑ i, (h i).val * D i) ≤ c

theorem precise (m : ℕ) (Λ : Finset ℝ) : ∃ ρ, 0 < ρ ∧ Precise m Λ ρ := by
  let I := (Fin m → ↥Λ) × ↥Λ
  let cost (i : I) (v : Box m) := (∑ j, (v j).val * (i.1 j).val) - i.2.val
  have cont (i : I) : Continuous (cost i) := by
    apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    exact fun j _ ↦ (continuous_subtype_val.comp (continuous_apply j)).mul continuous_const
  obtain ⟨ρ,rp,fit⟩ := finite_losses cost cont
  refine ⟨ρ,rp,fun g ↦ ?_⟩
  obtain ⟨h,hh⟩ := fit g
  refine ⟨h,fun D mem c hc good ↦ ?_⟩
  have l := hh ((fun i ↦ ⟨D i,mem i⟩),⟨c,hc⟩)
  change (∑ i, (g i).val * D i)-c ≤ ρ → (∑ i, (h i).val * D i)-c ≤ 0 at l
  exact sub_nonpos.mp (l (by linarith only [good]))

theorem precise_le (d : ℕ) (Λ : Finset ℝ) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ m ≤ d, Precise m Λ ρ := by
  induction d with
  | zero =>
    obtain ⟨ρ,rp,q⟩ := precise 0 Λ
    refine ⟨min ρ 1,lt_min rp zero_lt_one,min_le_right ..,?_⟩
    intro m hm
    have e : m = 0 := by omega
    subst m
    intro g
    obtain ⟨h,hh⟩ := q g
    exact ⟨h,fun D mem c hc l ↦ hh D mem c hc
      (l.trans (add_le_add le_rfl (min_le_left ..)))⟩
  | succ d ih =>
    obtain ⟨ρ,rp,rl,q⟩ := ih
    obtain ⟨σ,sp,t⟩ := precise (d+1) Λ
    refine ⟨min ρ σ,lt_min rp sp,(min_le_left ..).trans rl,?_⟩
    intro m hm g
    by_cases low : m ≤ d
    · obtain ⟨h,hh⟩ := q m low g
      exact ⟨h,fun D mem c hc l ↦ hh D mem c hc
        (l.trans (add_le_add le_rfl (min_le_left ..)))⟩
    have e : m = d+1 := by omega
    subst m
    obtain ⟨h,hh⟩ := t g
    exact ⟨h,fun D mem c hc l ↦ hh D mem c hc
      (l.trans (add_le_add le_rfl (min_le_right ..)))⟩

#print axioms precise_le

end Cerny179.Priced
