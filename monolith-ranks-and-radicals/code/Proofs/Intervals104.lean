/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bound104

/-!
# A pair test for the existence of the required family
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {Q A : Type*} [DecidableEq Q] [Fintype Q] {δ : A → Q → Q}

/-- These three local conditions, plus the cardinality condition, are enough.
Neither symmetry nor transitive closure of the intervals is required on input. -/
structure Intervals (δ : A → Q → Q) (R : Q → Q → Finset Q) (h : ℕ) : Prop where
  diag : ∀ x, R x x ⊆ {x}
  link : ∀ x y z, R x z ⊆ R x y ∪ R y z
  move : ∀ a x y, R (δ a x) (δ a y) ⊆ (R x y).image (δ a)
  large : ∀ x y, x ≠ y → h ≤ (R x y).card

namespace Intervals
variable {R : Q → Q → Finset Q} {h : ℕ}

omit [Fintype Q] in
def Closed (R : Q → Q → Finset Q) (E : Finset Q) :=
  ∀ x ∈ E, ∀ y ∈ E, R x y ⊆ E

open scoped Classical in
def family (I : Intervals δ R h) : Family Q where
  sets := univ.filter (Closed R)
  full := mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ ↦ subset_univ _⟩
  one x := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro _ hp _ hq
    rw [mem_singleton.mp hp,mem_singleton.mp hq]
    exact I.diag x
  meet := by
    intro E D he hd
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx y hy z hz
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨c,d⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨(mem_filter.mp he).2 x a y c hz,(mem_filter.mp hd).2 x b y d hz⟩
  join := by
    intro E D he hd ju
    obtain ⟨z,hz⟩ := ju
    obtain ⟨ze,zd⟩ := mem_inter.mp hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro x hx y hy w hw
    rcases mem_union.mp (I.link x z y hw) with xz|zy
    · rcases mem_union.mp hx with a|b
      · exact mem_union_left _ ((mem_filter.mp he).2 x a z ze xz)
      exact mem_union_right _ ((mem_filter.mp hd).2 x b z zd xz)
    rcases mem_union.mp hy with c|d
    · exact mem_union_left _ ((mem_filter.mp he).2 z ze y c zy)
    exact mem_union_right _ ((mem_filter.mp hd).2 z zd y d zy)

theorem closed_iff (I : Intervals δ R h) {E : Finset Q} :
    E ∈ I.family.sets ↔ Closed R E := by
  classical
  simp [family]

theorem stable (I : Intervals δ R h) : I.family.Stable δ := by
  intro a E he
  rw [closed_iff] at he ⊢
  intro _ hx _ hy
  obtain ⟨x,ex,rfl⟩ := mem_image.mp hx
  obtain ⟨y,ey,rfl⟩ := mem_image.mp hy
  exact (I.move a x y).trans (image_mono _ (he _ ex _ ey))

theorem gap (I : Intervals δ R h) : I.family.Gap h := by
  intro E he
  rw [closed_iff] at he
  rcases le_or_gt E.card 1 with t|t
  · exact Or.inl t
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp t
  exact Or.inr ((I.large x y ne).trans (card_le_card (he x hx y hy)))

theorem rank_triangle [Nonempty Q] (I : Intervals δ R h) (sync : Sync δ)
    (hh : 3 ≤ h) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ w : List A, w.length ≤ tri (allowance (Fintype.card Q) h k) ∧
      rk δ w + k ≤ Fintype.card Q :=
  Family.rank_triangle I.stable sync I.gap hh k hk

end Intervals

namespace Family
variable {F : Family Q} {h : ℕ}

open scoped Classical in
def hull (F : Family Q) (x y : Q) : Finset Q :=
  univ.filter (fun z ↦ ∀ D ∈ F.sets, x ∈ D → y ∈ D → z ∈ D)

@[simp] theorem mem_hull {x y z : Q} :
    z ∈ F.hull x y ↔ ∀ D ∈ F.sets, x ∈ D → y ∈ D → z ∈ D := by
  classical
  simp [hull]

@[simp] theorem hull_left (F : Family Q) (x y : Q) : x ∈ F.hull x y :=
  mem_hull.mpr fun _ _ a _ ↦ a

@[simp] theorem hull_right (F : Family Q) (x y : Q) : y ∈ F.hull x y :=
  mem_hull.mpr fun _ _ _ b ↦ b

theorem hull_sub {E : Finset Q} {x y : Q} (e : E ∈ F.sets) (a : x ∈ E) (b : y ∈ E) :
    F.hull x y ⊆ E := fun _ c ↦ mem_hull.mp c E e a b

theorem hull_mem (F : Family Q) (x y : Q) : F.hull x y ∈ F.sets := by
  let B := F.sets.filter (fun E ↦ x ∈ E ∧ y ∈ E)
  have ne : B.Nonempty := ⟨univ,mem_filter.mpr ⟨F.full,mem_univ _,mem_univ _⟩⟩
  obtain ⟨E,he,m⟩ := exists_min_image B card ne
  obtain ⟨u,a,b⟩ := mem_filter.mp he
  suffices E = F.hull x y by rwa [← this]
  apply Subset.antisymm _ (hull_sub u a b)
  intro z hz
  apply mem_hull.mpr
  intro D hd xD yD
  have k := m (E ∩ D) (mem_filter.mpr ⟨F.meet u hd,
    mem_inter.mpr ⟨a,xD⟩,mem_inter.mpr ⟨b,yD⟩⟩)
  have e : E ∩ D = E := eq_of_subset_of_card_le inter_subset_left k
  exact inter_subset_right (e.symm ▸ hz : z ∈ E ∩ D)

theorem intervals (cl : F.Stable δ) (gap : F.Gap h) : Intervals δ F.hull h where
  diag x := hull_sub (F.one x) (mem_singleton_self _) (mem_singleton_self _)
  link x y z := by
    apply hull_sub (F.join (F.hull_mem x y) (F.hull_mem y z)
      ⟨y,mem_inter.mpr ⟨F.hull_right _ _,F.hull_left _ _⟩⟩)
    · exact mem_union_left _ (F.hull_left _ _)
    exact mem_union_right _ (F.hull_right _ _)
  move a x y := hull_sub (cl a _ (F.hull_mem _ _))
    (mem_image_of_mem _ (F.hull_left x y)) (mem_image_of_mem _ (F.hull_right x y))
  large x y hxy := (gap _ (F.hull_mem x y)).resolve_left
    (fun b ↦ hxy (card_le_one.mp b x (F.hull_left _ _) y (F.hull_right _ _)))

end Family

theorem interval_criterion (δ : A → Q → Q) (h : ℕ) :
    (∃ F : Family Q, F.Stable δ ∧ F.Gap h) ↔
    ∃ R : Q → Q → Finset Q, Intervals δ R h := by
  constructor
  · rintro ⟨F,cl,g⟩
    exact ⟨F.hull,Family.intervals cl g⟩
  rintro ⟨R,i⟩
  exact ⟨i.family,i.stable,i.gap⟩

#print axioms interval_criterion
#print axioms Intervals.rank_triangle

end Cerny104
