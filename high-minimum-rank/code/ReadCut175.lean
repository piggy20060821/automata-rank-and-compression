/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rise175

/-!
# One exact transversal with a local test of incompatible pairs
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

/-- Reading a column against a transported row. -/
def readout (f : Q → ℚ) : (Q → ℚ) →ₗ[ℚ] ℚ where
  toFun g := ∑ x, g x * f x
  map_add' u v := by simp [add_mul,sum_add_distrib]
  map_smul' c u := by simp [mul_sum,mul_assoc]

theorem read_point (f : Q → ℚ) (x : Q) : readout f (point x) = f x := by
  simp [readout,point]

theorem read_mark (f : Q → ℚ) (S : Finset Q) : readout f (mark S) = ∑ x ∈ S, f x := by
  simp [mark,map_sum,read_point]

theorem read_row (f : Q → ℚ) (S : Finset Q) (a : Q → Q) :
    readout f (row S a) = ∑ x ∈ S, f (a x) := by
  simp [row,map_sum,read_point]

/-- Every member of the family has one representative in this test set. -/
def ExactOne (F : Set (Finset Q)) (C : Finset Q) : Prop :=
  ∀ ⦃I⦄, I ∈ F → ∃ x ∈ I, x ∈ C ∧ ∀ y ∈ I, y ∈ C → y = x

/-- The column cancels on distinct points of C unless a short word can identify them.
The short word may depend on the pair. -/
def Reads (δ : A → Q → Q) (C : Finset Q) (b : ℕ) (f : Q → ℚ) : Prop :=
  (∃ x ∈ C, f x ≠ 0) ∧ (∀ x ∉ C, f x = 0) ∧
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≠ y → ¬ MeetBy δ b x y → f x + f y = 0

theorem Reads.cancel (h : Reads δ C b f) (e : ExactOne F C)
    (hi : I ∈ F) (hj : J ∈ F)
    (far : ∀ x ∈ I, ∀ y ∈ J, x ≠ y → ¬ MeetBy δ b x y) :
    readout f (mark (symmDiff I J)) = 0 := by
  obtain ⟨x,hx,cx,xi⟩ := e hi
  obtain ⟨y,hy,cy,yj⟩ := e hj
  rw [read_mark]
  by_cases xy : x = y
  · subst y
    apply sum_eq_zero
    intro z hz
    apply h.2.1
    intro cz
    rcases mem_symmDiff.mp hz with ⟨i,j⟩|⟨j,i⟩
    · exact j ((xi z i cz).symm ▸ hy)
    · exact i ((yj z j cz).symm ▸ hx)
  · have sub : ({x,y} : Finset Q) ⊆ symmDiff I J := by
      apply insert_subset
      · exact mem_symmDiff.mpr (Or.inl ⟨hx,fun j => xy (yj x j cx)⟩)
      exact singleton_subset_iff.mpr
        (mem_symmDiff.mpr (Or.inr ⟨hy,fun i => xy (xi y i cy).symm⟩))
    have eq : (∑ z ∈ ({x,y} : Finset Q), f z) = ∑ z ∈ symmDiff I J, f z := by
      apply sum_subset sub
      intro z hz out
      apply h.2.1
      intro cz
      rcases mem_symmDiff.mp hz with ⟨i,_⟩|⟨j,_⟩
      · exact out (mem_insert.mpr (Or.inl (xi z i cz)))
      exact out (mem_insert.mpr (Or.inr (mem_singleton.mpr (yj z j cz))))
    rw [← eq, sum_pair xy]
    exact h.2.2 cx cy xy (far x hx y hy xy)

end Cerny175
