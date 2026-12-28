/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestCost175

/-!
# Why a merge makes the signed readout nonzero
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

/-- A target for which every actual image at the bottom has a unique representative. -/
def Accessible (δ : A → Q → Q) (f : Q → ℚ) : Prop :=
  ∀ x, ∃ w : List A, f (run δ w x) ≠ 0

omit [Fintype Q] [DecidableEq Q] in
theorem Reads.accessible (h : Reads δ C b f) (sc : TransitiveAction δ) : Accessible δ f := by
  intro x
  obtain ⟨y,_,ne⟩ := h.1
  obtain ⟨w,e⟩ := sc x y
  exact ⟨w,by rwa [e]⟩

/-- A nonempty input has a nonzero readout after mapping it into a single member
of the family and routing any one of its points to the support of the test. -/
theorem test_output (h : Reads δ C b f) (e : ExactOne F C) (u : U ∈ F)
    (s : go δ S w ⊆ U) (x₀ : x ∈ S) (ne : f (run δ w x) ≠ 0) :
    readout f (row S (run δ w)) ≠ 0 := by
  obtain ⟨y,_,_,unique⟩ := e u
  have choose (z : Q) (hz : z ∈ S) (nz : f (run δ w z) ≠ 0) : run δ w z = y :=
    unique _ (s (run_mem hz δ w)) (by_contra fun ho => nz (h.2.1 _ ho))
  let D := S.filter fun z => run δ w z = y
  have pos : 0 < D.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨x₀,choose x x₀ ne⟩⟩
  have ny : f y ≠ 0 := by rwa [← choose x x₀ ne]
  have eq : (∑ z ∈ D, f (run δ w z)) = ∑ z ∈ S, f (run δ w z) := by
    refine sum_subset (filter_subset _ _) ?_
    intro z hz no
    by_contra nz
    exact no (mem_filter.mpr ⟨hz,choose z hz nz⟩)
  rw [read_row,← eq,sum_congr rfl (g := fun _ => f y)
    (fun z hz => congrArg f (mem_filter.mp hz).2),sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') ny

/-- No transitivity is needed once a supported target can be reached from every point. -/
theorem escape (h : Reads δ C b f) (e : ExactOne F C) (hf : Invariant δ F)
    (access : Accessible δ f) (u : out δ z ∈ F) (i : I ∈ F) (j : J ∈ F)
    (hx : x ∈ go δ I p) (nx : x ∉ go δ J p) : Escape δ F p f := by
  obtain ⟨w,n⟩ := access (run δ z x)
  refine ⟨I,i,J,j,z++w,?_⟩
  have sub : go δ (symmDiff (go δ I p) (go δ J p)) (z++w) ⊆ go δ (out δ z) w := by
    rw [go_append]
    exact go_mono δ (go_sub δ _ z) w
  exact test_output h e (hf u w) sub (mem_symmDiff.mpr (Or.inl ⟨hx,nx⟩))
    (by simpa only [run_cat,Function.comp_apply] using n)

end Cerny175
