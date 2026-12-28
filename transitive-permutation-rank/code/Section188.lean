/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Joint188
public import Signs188

/-!
# A single section keeps every cheap edge in its signed class
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

variable {σ : Q → Fin K → Bool} {f : Q → Q} {x y : Q} {U : I → Finset Q}

def edge (δ : A → Q → Q) (R : Finset Q) (θ : ℝ) (x y : Q) : Prop :=
  x ∈ R ∧ y ∈ R ∧ x ≠ y ∧ ∃ w : List A, θ * w.length < 1 ∧ run δ w x = run δ w y

def component (δ : A → Q → Q) (R : Finset Q) (θ : ℝ) (x : Q) : Finset Q :=
  R.filter fun y ↦ Relation.ReflTransGen (edge δ R θ) x y

def bipartite (δ : A → Q → Q) (R : Finset Q) (θ : ℝ) : Prop :=
  ∃ c : Q → Bool, ∀ x y, edge δ R θ x y → c x ≠ c y

omit [Fintype Q] in
theorem section_exists (δ : A → Q → Q) (P : Finset Q) (v : List A) :
    ∃ f : Q → Q, (∀ y ∈ go δ P v, f y ∈ P ∧ run δ v (f y) = y) ∧
      Set.InjOn f (go δ P v) := by
  have h (y : Q) : ∃ x, y ∈ go δ P v → x ∈ P ∧ run δ v x = y := by
    by_cases m : y ∈ go δ P v
    · obtain ⟨x,hx,e⟩ := mem_go.mp m
      exact ⟨x,fun _ ↦ ⟨hx,e⟩⟩
    · exact ⟨y,fun l ↦ (m l).elim⟩
  choose f hf using h
  refine ⟨f,hf,fun x hx y hy e ↦ ?_⟩
  exact (hf x hx).2.symm.trans ((congrArg (run δ v) e).trans (hf y hy).2)

omit [Fintype Q] in
theorem opposite (pull : ∀ y ∈ go δ P v, f y ∈ P ∧ run δ v (f y) = y)
    (low : ∀ w : List A,
      bill δ (moved δ U v) (moved δ (fun i ↦ P \ U i) v) w ≤ θ * w.length)
    (xy : edge δ (go δ P v) θ x y) (i : I) : bit (U i) (f x) ≠ bit (U i) (f y) := by
  obtain ⟨hx,hy,ne,w,short,col⟩ := xy
  have a := (bill_ge δ (moved δ U v)
    (moved δ (fun i ↦ P \ U i) v) w i).trans_lt ((low w).trans_lt short)
  obtain ⟨mx,ex⟩ := pull x hx
  obtain ⟨my,ey⟩ := pull y hy
  intro b
  have iff : f x ∈ U i ↔ f y ∈ U i := by simpa [bit] using b
  change lost δ w (go δ (U i) v) + lost δ w (go δ (P \ U i) v) < 1 at a
  by_cases h : f x ∈ U i
  · have cx : x ∈ go δ (U i) v := mem_go.mpr ⟨f x,h,ex⟩
    have cy : y ∈ go δ (U i) v := mem_go.mpr ⟨f y,iff.mp h,ey⟩
    linarith only [unit cx cy ne col, a, lost_nonneg δ w (go δ (P \ U i) v)]
  have cx : x ∈ go δ (P \ U i) v := mem_go.mpr ⟨f x,mem_sdiff.mpr ⟨mx,h⟩,ex⟩
  have cy : y ∈ go δ (P \ U i) v :=
    mem_go.mpr ⟨f y,mem_sdiff.mpr ⟨my,mt iff.mpr h⟩,ey⟩
  linarith only [unit cx cy ne col, a, lost_nonneg δ w (go δ (U i) v)]

omit [Fintype Q] [DecidableEq Q] in
theorem stays (flip : ∀ x y, edge δ R θ x y → ∀ h, σ x h ≠ σ y h)
    (path : Relation.ReflTransGen (edge δ R θ) x y) : parallel σ x y := by
  induction path with
  | refl => exact ⟨true,fun _ ↦ rfl⟩
  | @tail y z _ e ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨!b,fun i ↦ ?_⟩
    have h : σ y i = !(σ z i) := (Bool.not_eq.mpr (flip y z e i).symm).symm
    rw [hb,h]
    cases b <;> simp

omit [Fintype Q] [DecidableEq Q] in
theorem components (flip : ∀ x y, edge δ R θ x y → ∀ h, σ x h ≠ σ y h)
    (small : ∀ x ∈ R, (piece R σ x).card ≤ M) (k : 0 < K) :
    bipartite δ R θ ∧ ∀ x ∈ R, (component δ R θ x).card ≤ M := by
  refine ⟨⟨fun x ↦ σ x ⟨0,k⟩,fun x y xy ↦ flip x y xy _⟩,fun x hx ↦ ?_⟩
  refine le_trans (card_le_card ?_) (small x hx)
  intro y hy
  obtain ⟨m,l⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨m,stays flip l⟩

#print axioms components
#print axioms opposite

end Cerny188.Charts
