/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CutRows175

/-!
# Actual trajectories before the first collision
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

omit [Fintype Q] in
theorem see_restricted (inj : Set.InjOn (run δ w) ↑S) (u : U ⊆ S) (x₀ : x ∈ S) :
    run δ w x ∈ go δ U w ↔ x ∈ U := by
  refine ⟨fun m => ?_,fun h => run_mem h _ _⟩
  obtain ⟨y,hy,e⟩ := mem_go.mp m
  rwa [← inj (u hy) x₀ e]

omit [Fintype Q] in
theorem diff_image (inj : Set.InjOn (run δ w) ↑S) (u : U ⊆ S) (v : V ⊆ S) :
    go δ (symmDiff U V) w = symmDiff (go δ U w) (go δ V w) := by
  ext z
  by_cases hz : z ∈ go δ S w
  · obtain ⟨x,hx,rfl⟩ := mem_go.mp hz
    have c : symmDiff U V ⊆ S := symmDiff_subset_union.trans (union_subset u v)
    rw [see_restricted inj c hx]
    simp only [mem_symmDiff,see_restricted inj u hx,see_restricted inj v hx]
  · have c : symmDiff U V ⊆ S := symmDiff_subset_union.trans (union_subset u v)
    exact iff_of_false
      (fun e => hz (go_mono δ c w e))
      (fun e => hz (union_subset (go_mono δ u w) (go_mono δ v w) (symmDiff_subset_union e)))

/-- A fixed disagreement is pushed as a row of counts, retaining multiplicity. -/
def trace (δ : A → Q → Q) (p : List A) (I J : Finset Q) (w : List A) :=
  row (symmDiff (go δ I p) (go δ J p)) (run δ w)

omit [Fintype Q] in
theorem trace_nil (δ : A → Q → Q) (p : List A) (I J : Finset Q) :
    trace δ p I J [] = cut δ p I J := rfl

theorem trace_one (δ : A → Q → Q) (p : List A) (I J : Finset Q) (w : List A) (a : A) :
    push (δ a) (trace δ p I J w) = trace δ p I J (w ++ [a]) := by
  rw [trace,trace,push_row,run_cat]
  rfl

theorem trace_cost (h : (go δ (out δ p) w).card = (out δ p).card)
    (I J : Finset Q) :
    trace δ p I J w = cut δ (p++w) I J := by
  have i := go_sub δ I p
  have j := go_sub δ J p
  have s : symmDiff (go δ I p) (go δ J p) ⊆ out δ p :=
    symmDiff_subset_union.trans (union_subset i j)
  have t : trace δ p I J w = mark (go δ (symmDiff (go δ I p) (go δ J p)) w) :=
    row_full (keep s h)
  rw [t,diff_image (go_inj h.ge) i j,cut,go_append,go_append]

/-- A family stable under every word. -/
def Invariant (δ : A → Q → Q) (F : Set (Finset Q)) : Prop :=
  ∀ ⦃I⦄, I ∈ F → ∀ w, go δ I w ∈ F

/-- No word up to the specified length lowers the current rank. -/
def Holds (δ : A → Q → Q) (p : List A) (t : ℕ) : Prop :=
  ∀ ⦃w : List A⦄, w.length ≤ t → (go δ (out δ p) w).card = (out δ p).card

theorem Holds.shorter (h : Holds δ p t) (le : i ≤ t) : Holds δ p i :=
  fun _ hw => h (hw.trans le)

end Cerny175
