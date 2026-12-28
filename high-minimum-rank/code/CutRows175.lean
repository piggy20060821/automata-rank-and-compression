/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Singletons175

/-!
# Linear agreement of cut rows outside the colliding fibres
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

/-- Both sides of the disagreement have positive sign. -/
def cut (δ : A → Q → Q) (p : List A) (I J : Finset Q) :=
  mark (symmDiff (go δ I p) (go δ J p))

def cuts (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) :=
  Submodule.span ℚ {f | ∃ I ∈ F, ∃ J ∈ F, cut δ p I J = f}

omit [Fintype Q] in
theorem cut_mem (δ : A → Q → Q) (p : List A) (hi : I ∈ F) (hj : J ∈ F) :
    cut δ p I J ∈ cuts δ F p := Submodule.subset_span ⟨I,hi,J,hj,rfl⟩

omit [Fintype Q] in
theorem sees (hx : ∀ y, run δ p y = run δ p x → y = x) (I : Finset Q) :
    run δ p x ∈ go δ I p ↔ x ∈ I := by
  refine ⟨fun he => ?_, fun h => run_mem h δ p⟩
  obtain ⟨y,hy,eq⟩ := mem_go.mp he
  rwa [← hx y eq]

omit [Fintype Q] in
theorem recovers (hx : ∀ y, run δ p y = run δ p x → y = x) (I J : Finset Q) :
    cut δ p I J (run δ p x) = cut δ [] I J x := by
  simp only [cut,mark_apply,go_nil,mem_symmDiff,sees hx]

theorem point_span (h : ∀ x ∉ S, f x = 0) :
    f ∈ Submodule.span ℚ (↑(S.image point) : Set (Q → ℚ)) := by
  have eq : f = ∑ x ∈ S, f x • point x := by
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y ∈ S
    · rw [sum_eq_single_of_mem y hy]
      · simp [point]
      intro x _ ne
      simp [point,ne]
    rw [h y hy]
    symm
    exact sum_eq_zero fun x hx => by simp [point,show x ≠ y from fun e => hy (e ▸ hx)]
  rw [eq]
  refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (show point x ∈ S.image point from mem_image_of_mem _ hx)

theorem budget (δ : A → Q → Q) (F : Set (Finset Q)) (p : List A) :
    finrank ℚ (cuts δ F []) ≤
      finrank ℚ (cuts δ F p) + 2 * (Fintype.card Q - (out δ p).card) := by
  obtain ⟨S,sz,h⟩ := exceptions (run δ p)
  let T := LinearMap.funLeft ℚ ℚ (run δ p)
  let B := Submodule.span ℚ (↑(S.image point) : Set (Q → ℚ))
  have cover : cuts δ F [] ≤ (cuts δ F p).map T ⊔ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨I,hi,J,hj,rfl⟩
    refine Submodule.mem_sup.mpr ⟨T (cut δ p I J), ⟨_,cut_mem δ p hi hj,rfl⟩,
      cut δ [] I J - T (cut δ p I J), ?_, add_sub_cancel _ _⟩
    apply point_span
    intro x hx
    exact sub_eq_zero.mpr (recovers (h x hx) I J).symm
  have szB : finrank ℚ B ≤ S.card :=
    (finrank_span_finset_le_card (R := ℚ) (S.image point)).trans card_image_le
  change S.card ≤ 2 * (Fintype.card Q - (out δ p).card) at sz
  have eq := Submodule.finrank_sup_add_finrank_inf_eq ((cuts δ F p).map T) B
  have mono := Submodule.finrank_mono cover
  have le := Submodule.finrank_map_le T (cuts δ F p)
  omega

end Cerny175
