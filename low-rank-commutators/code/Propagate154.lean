/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Band154

/-!
# An extra round certifies the rank of every word
-/

@[expose] public section

noncomputable section

namespace Cerny154

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z I : Finset Q} {x y z u v : Q} {a : A} {w : List A}
    {c e d D l L B J K k n t s : ℕ} {G H : Q → Finset Q} {𝒞 : Finset Q → Prop}
    {P : Q → Q → Prop}

/-- Every one-letter collision, and every earlier edge after a letter, is
already present in the second graph. -/
structure Pulls (δ : A → Q → Q) (G H : Q → Finset Q) : Prop where
  same : ∀ (a : A) ⦃x y : Q⦄, x ≠ y → δ a x = δ a y → y ∈ H x
  pre : ∀ (a : A) ⦃x y : Q⦄, δ a y ∈ G (δ a x) → y ∈ H x

theorem Band.step (b : Band G H d D c) (p : Pulls δ G H) (m : Largest G I) (a : A) :
    Largest G (I.image (δ a)) ∧ (I.image (δ a)).card = I.card := by
  have q := b.preserve m
  have e : (I.image (δ a)).card = I.card := by
    apply card_image_iff.mpr
    intro x i y j same
    exact Classical.byContradiction fun h ↦ q i j (p.same a h same)
  refine ⟨⟨?_,fun Y r ↦ e.symm ▸ m.2 Y r⟩,e⟩
  intro x i y j adj
  obtain ⟨u,l,rfl⟩ := mem_image.mp i
  obtain ⟨v,r,rfl⟩ := mem_image.mp j
  exact q l r (p.pre a adj)

theorem Band.words (b : Band G H d D c) (p : Pulls δ G H) (m : Largest G I) (w : List A) :
    Largest G (go δ I w) ∧ (go δ I w).card = I.card := by
  induction w generalizing I with
  | nil => simpa using m
  | cons a w ih =>
    change Largest G (go δ I ([a]++w)) ∧ (go δ I ([a]++w)).card = I.card
    rw [go_append,go_one]
    obtain ⟨j,k⟩ := b.step p m a
    exact ⟨(ih j).1,(ih j).2.trans k⟩

theorem Band.rank (b : Band G H d D c) (p : Pulls δ G H) (w : List A) :
    Fintype.card Q ≤ 2*(out δ w).card := by
  obtain ⟨I,best⟩ := has_largest G
  have h := b.half best
  rw [← (b.words p best w).2] at h
  exact h.trans (Nat.mul_le_mul_left _ (card_le_card (go_mono δ (subset_univ I) w)))

/-- Even if some queries are directed, retain only the bidirectional edges. -/
def net (δ : A → Q → Q) (𝒞 : Finset Q → Prop) (t : ℕ) (x : Q) : Finset Q :=
  univ.filter fun y ↦ Clash δ 𝒞 t x y ∧ Clash δ 𝒞 t y x

omit [DecidableEq Q] in
theorem edge : y ∈ net δ 𝒞 t x ↔ Clash δ 𝒞 t x y ∧ Clash δ 𝒞 t y x := by
  simp [net]

omit [DecidableEq Q] in
theorem flip_edge (m : y ∈ net δ 𝒞 t x) : x ∈ net δ 𝒞 t y := edge.mpr (edge.mp m).symm

omit [DecidableEq Q] in
theorem net_mono (h : s ≤ t) (x : Q) : net δ 𝒞 s x ⊆ net δ 𝒞 t x := by
  intro y l
  exact edge.mpr ⟨.add h (edge.mp l).1,.add h (edge.mp l).2⟩

omit [DecidableEq Q] in
theorem net_pulls (δ : A → Q → Q) (𝒞 : Finset Q → Prop) (t : ℕ) :
    Pulls δ (net δ 𝒞 t) (net δ 𝒞 (t+1)) := by
  constructor
  · intro a x y ne same
    exact net_mono (by omega : 1 ≤ t+1) x
      (edge.mpr ⟨.merge a ne same,.merge a ne.symm same.symm⟩)
  · intro a x y m
    exact edge.mpr ⟨.pre a (edge.mp m).1,.pre a (edge.mp m).2⟩

#print axioms Band.rank

theorem across_pair (h : 𝒞 {x,y}) (m : u ∈ net δ 𝒞 t x) (j : v ∈ net δ 𝒞 t y) :
    v ∈ net δ 𝒞 t u := by
  apply edge.mpr
  constructor
  · apply Clash.resolve h (mem_insert_of_mem (mem_singleton_self _)) _ (edge.mp j).1
    intro z hz ne
    have e : z = x := (mem_insert.mp hz).resolve_right fun r ↦ ne (mem_singleton.mp r)
    exact e ▸ (edge.mp m).2
  · apply Clash.resolve h (mem_insert_self _ _) _ (edge.mp m).1
    intro z hz ne
    have e : z = y := mem_singleton.mp ((mem_insert.mp hz).resolve_left ne)
    exact e ▸ (edge.mp j).2

/-- A compulsory pair at each vertex supplies the common part needed in Band. -/
def Paired (𝒞 : Finset Q → Prop) := ∀ x, ∃ y, y ≠ x ∧ 𝒞 {x,y}

theorem net_band (pa : Paired 𝒞) (no : ∀ x, ¬ Clash δ 𝒞 (t+1) x x)
    (low : ∀ x, d ≤ (net δ 𝒞 t x).card)
    (high : ∀ x, (net δ 𝒞 (t+1) x).card ≤ D)
    (close : D*D < (2*d)*d) :
    Band (net δ 𝒞 t) (net δ 𝒞 (t+1)) d D d := by
  have narrow : D < 2*d := by
    by_contra! l
    exact close.not_ge (Nat.mul_le_mul l (show d ≤ D by omega))
  let H := net δ 𝒞 (t+1)
  have core (x : Q) : ∃ U : Finset Q,
      d ≤ U.card ∧ Disjoint U (H x) ∧ ∀ y ∈ H x, U ⊆ H y := by
    obtain ⟨y,_,m⟩ := pa x
    refine ⟨H y,(low y).trans (card_le_card (net_mono (Nat.le_succ _) y)),?_,?_⟩
    · exact disjoint_left.mpr fun z j i ↦ no z (edge.mp (across_pair m i j)).1
    · exact fun _ i _ j ↦ across_pair m i j
  refine ⟨low,high,close,narrow,fun _ _ h ↦ flip_edge h,fun _ _ h ↦ flip_edge h,
    fun _ ↦ net_mono (Nat.le_succ _) _,?_,?_⟩
  · intro x y xy z xz yz
    obtain ⟨U,k,j,t⟩ := core x
    obtain ⟨V,m,_,f⟩ := core z
    have h : Disjoint U V := disjoint_left.mpr fun _ i e ↦
      disjoint_left.mp j i (f x (flip_edge xz) e)
    have lo := (card_le_card (union_subset (t y xy) (f y (flip_edge yz)))).trans (high y)
    rw [card_union_of_disjoint h] at lo
    omega
  · rintro x y ⟨z,i,j⟩
    obtain ⟨U,k,_,f⟩ := core z
    exact ⟨U,k,f x (flip_edge i),f y (flip_edge j)⟩

theorem net_rank (pa : Paired 𝒞) (no : ∀ x, ¬ Clash δ 𝒞 (t+1) x x)
    (low : ∀ x, d ≤ (net δ 𝒞 t x).card)
    (high : ∀ x, (net δ 𝒞 (t+1) x).card ≤ D)
    (close : D*D < (2*d)*d) (w : List A) :
    Fintype.card Q ≤ 2 * (out δ w).card :=
  (net_band pa no low high close).rank (net_pulls ..) w

#print axioms net_rank

end Cerny154
