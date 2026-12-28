/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Signals189

/-!
# Singleton outputs and true coalescences of a signed row
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


/-- No other input of S has the same output as x. -/
def single (δ : A → Q → Q) (S : Finset Q) (w : List A) (x : Q) : Prop :=
  ∀ y ∈ S, run δ w y = run δ w x → y = x

omit [DecidableEq A] in
/-- Every unshared image contributes its original nonzero sign. -/
theorem single.survives (a : single δ S w x) (σ : Q → Fin K → Bool) (i : Fin K)
    (hx : x ∈ S) : run δ w x ∈ bearing (act δ w (wave σ i S)) := by
  rw [mem_bearing,act_apply,sum_eq_single_of_mem x (mem_univ x)]
  · rw [ite_eq_left rfl]
    exact (wave_ne ..).mpr hx
  intro y _ ne
  by_cases hy : y ∈ S
  · exact ite_eq_right (fun e ↦ ne (a y hy e))
  simp [wave,hy]

omit [DecidableEq A] in
theorem carrier_sub (δ : A → Q → Q) (S : Finset Q) (w : List A)
    (σ : Q → Fin K → Bool) (i : Fin K) :
    bearing (act δ w (wave σ i S)) ⊆ go δ S w := by
  intro x hx
  by_contra absent
  apply mem_bearing.mp hx
  rw [act_apply]
  refine sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ S
  · exact ite_eq_right (fun e ↦ absent (mem_go.mpr ⟨y,hy,e⟩))
  simp [wave,hy]

omit [DecidableEq A] in
theorem double_gone (ok : legal δ σ S w) (i : Fin K)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (eq : run δ w x = run δ w y) :
    run δ w x ∉ bearing (act δ w (wave σ i S)) := by
  rw [mem_bearing,not_ne_iff,act_apply,sum_eq_add x y ne _ (by simp) (by simp)]
  · have opp := ok x hx y hy ne eq i
    cases a : σ x i <;> cases c : σ y i <;> simp [wave,hx,hy,eq,a,c] at opp ⊢
  intro r _ different
  by_cases h : r ∈ S
  · exact ite_eq_right fun e ↦ different.2 (unique ok i hx h hy different.1.symm ne e.symm eq)
  simp [wave,h]

omit [DecidableEq A] in
theorem single_iff (ok : legal δ σ S w) (i : Fin K) (hx : x ∈ S) :
    single δ S w x ↔ run δ w x ∈ bearing (act δ w (wave σ i S)) := by
  refine ⟨fun eq ↦ eq.survives _ _ hx,?_⟩
  intro mem y hy eq
  by_contra ne
  exact double_gone ok i hx hy (Ne.symm ne) eq.symm mem

omit [Fintype Q] [DecidableEq A] in
theorem crowded (loss : R.card ≤ (go δ R w).card + s) :
    (R.filter fun x ↦ ¬single δ R w x).card ≤ 2*s := by
  let E := R.filter fun x ↦ ¬single δ R w x
  let Y := go δ E w
  have sub : E ⊆ R := filter_subset ..
  have low (y : Q) (hy : y ∈ Y) : 2 ≤ (R.filter fun x ↦ run δ w x = y).card := by
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
    have f := (mem_filter.mp hx).2
    unfold single at f
    push Not at f
    obtain ⟨a,b,c,d⟩ := f
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨b,c⟩,x,mem_filter.mpr ⟨sub hx,rfl⟩,d⟩
  have high := Cerny167.upper_sources (Subset.refl _) loss Y
  rw [inter_eq_left.mpr (go_mono δ sub w)] at high
  change (sources δ R w Y).card ≤ Y.card + s at high
  have two : 2*Y.card ≤ (sources δ R w Y).card := by
    rw [card_eq_sum_card_fiberwise (f:=run δ w) (t:=Y)
      (s:=sources δ R w Y) (fun x hx ↦ (mem_sources.mp hx).2)]
    rw [show 2*Y.card = ∑ _ ∈ Y, (2 : ℕ) by simp [mul_comm]]
    refine sum_le_sum fun y hy ↦ (low y hy).trans (card_le_card ?_)
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sources.mpr ⟨m,by rwa [e]⟩,e⟩
  have p : E ⊆ sources δ R w Y := fun x hx ↦
    mem_sources.mpr ⟨sub hx,mem_go.mpr ⟨x,hx,rfl⟩⟩
  exact (card_le_card p).trans (by omega)

end Cerny189.Follow
