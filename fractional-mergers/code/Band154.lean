/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Pin154
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Independent sets in two consecutive conflict graphs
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

def Quiet (G : Q → Finset Q) (I : Finset Q) : Prop :=
  ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → y ∉ G x

def Largest (G : Q → Finset Q) (I : Finset Q) : Prop :=
  Quiet G I ∧ ∀ Y, Quiet G Y → Y.card ≤ I.card

def Across (H : Q → Finset Q) (x y : Q) : Prop :=
  ∃ z, z ∈ H x ∧ z ∈ H y

def twoSteps (H : Q → Finset Q) (x : Q) : Finset Q :=
  univ.filter (Across H x)

omit [DecidableEq Q] in
@[simp] theorem mem_twoSteps : y ∈ twoSteps H x ↔ Across H x y := by
  simp [twoSteps]

omit [Fintype Q] [DecidableEq Q] in
theorem Across.symm (h : Across H x y) : Across H y x := by
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,b,a⟩

/-- One step of a transformation is enough if the two graphs overlap densely. -/
structure Band (G H : Q → Finset Q) (d D c : ℕ) : Prop where
  low : ∀ x, d ≤ (G x).card
  high : ∀ x, (H x).card ≤ D
  tight : D * D < (2*d)*c
  narrow : D < 2*c
  flipG : ∀ ⦃x y⦄, y ∈ G x → x ∈ G y
  flip : ∀ ⦃x y⦄, y ∈ H x → x ∈ H y
  mono : ∀ ⦃x⦄, G x ⊆ H x
  triangle : ∀ x, Quiet H (H x)
  shared : ∀ ⦃x y⦄, Across H x y →
    ∃ W : Finset Q, c ≤ W.card ∧ W ⊆ H x ∧ W ⊆ H y

namespace Band

omit [Fintype Q] in
theorem crossing (b : Band G H d D c) (m : Across H x y) :
    c ≤ (H x ∩ H y).card := by
  obtain ⟨W,size,s,t⟩ := b.shared m
  exact size.trans (card_le_card (subset_inter s t))

omit [Fintype Q] in
theorem join (b : Band G H d D c) (m : Across H x y) (n : Across H y z) :
    Across H x z := by
  by_contra miss
  have dis : Disjoint (H x ∩ H y) (H y ∩ H z) := by
    exact disjoint_left.mpr fun i l r ↦ miss ⟨i,(mem_inter.mp l).1,(mem_inter.mp r).2⟩
  have a := (card_le_card (union_subset (inter_subset_right (s₁:=H x) (s₂:=H y))
    (inter_subset_left (s₁:=H y) (s₂:=H z)))).trans (b.high y)
  rw [card_union_of_disjoint dis] at a
  have u := b.crossing m
  have v := b.crossing n
  have := b.narrow
  omega

theorem small (b : Band G H d D c) (x : Q) : (twoSteps H x).card < 2*d := by
  apply Nat.lt_of_mul_lt_mul_right (a:=c)
  apply lt_of_le_of_lt _ b.tight
  apply le_trans _ (Nat.mul_le_mul_right D (b.high x))
  apply card_mul_le_card_mul (fun z y ↦ y ∈ H z)
  · intro z mz
    apply (b.crossing (mem_twoSteps.mp mz)).trans
    apply card_le_card
    exact fun a i ↦ (mem_bipartiteAbove _).mpr (mem_inter.mp i)
  · intro y _
    apply le_trans _ (b.high y)
    apply card_le_card
    exact fun a i ↦ b.flip ((mem_bipartiteBelow _).mp i).2

end Band
#print axioms Band.small

omit [DecidableEq Q] in
theorem has_largest (G : Q → Finset Q) : ∃ I, Largest G I := by
  let M := univ.filter (Quiet G)
  have m : M.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Quiet]⟩⟩
  obtain ⟨I,i,g⟩ := exists_max_image M Finset.card m
  exact ⟨I,(mem_filter.mp i).2,fun Y h ↦ g _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

omit [Fintype Q] in
theorem Largest.touches (L : Largest G I) (sym : ∀ ⦃x y⦄, y ∈ G x → x ∈ G y)
    (nx : x ∉ G x) (m : x ∉ I) : ∃ y ∈ I, y ∈ G x := by
  by_contra! f
  have u : Quiet G (insert x I) := by
    intro a i b j
    rcases mem_insert.mp i with rfl|ia
    · rcases mem_insert.mp j with rfl|j
      · exact nx
      · exact f b j
    · rcases mem_insert.mp j with rfl|j
      · exact fun h ↦ f _ ia (sym h)
      · exact L.1 ia j
  have := L.2 _ u
  rw [card_insert_of_notMem m] at this
  omega

theorem Band.exchange (b : Band G H d D c) (L : Largest G I) (i : x ∈ I) :
    d ≤ (I ∩ twoSteps H x).card := by
  let B := twoSteps H x
  have dis : Disjoint (I \ B) (G x) :=
    disjoint_left.mpr fun _ m ↦ L.1 i (mem_sdiff.mp m).1
  have quiet : Quiet G ((I \ B) ∪ G x) := by
    intro y a z c adj
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp c with c|c
    · exact L.1 (mem_sdiff.mp a).1 (mem_sdiff.mp c).1 adj
    · exact (mem_sdiff.mp a).2 (mem_twoSteps.mpr ⟨z,b.mono c,b.mono adj⟩)
    · exact (mem_sdiff.mp c).2 (mem_twoSteps.mpr ⟨y,b.mono a,b.mono (b.flipG adj)⟩)
    · exact b.triangle x (b.mono a) (b.mono c) (b.mono adj)
  have le := L.2 _ quiet
  rw [card_union_of_disjoint dis] at le
  have s := card_sdiff_add_card_inter I B
  have u := b.low x
  change d ≤ (I ∩ B).card
  omega

theorem Band.exclusion (b : Band G H d D c) (L : Largest G I)
    (i : x ∈ I) (j : y ∈ I) (sub : G y ⊆ twoSteps H x) : False := by
  have m := b.exchange L i
  have dis : Disjoint (I ∩ twoSteps H x) (G y) :=
    disjoint_left.mpr fun _ e ↦ L.1 j (mem_inter.mp e).1
  have a := (card_le_card (union_subset (inter_subset_right (s₁:=I)) sub)).trans_lt (b.small x)
  rw [card_union_of_disjoint dis] at a
  have c := b.low y
  omega

theorem Band.preserve (b : Band G H d D c) (L : Largest G I) : Quiet H I := by
  intro x i y j h
  apply b.exclusion L i j
  exact fun _ m ↦ mem_twoSteps.mpr ⟨y,h,b.mono (b.flipG m)⟩

theorem Band.half (b : Band G H d D c) (L : Largest G I) :
    Fintype.card Q ≤ 2 * I.card := by
  have ir : ∀ x, x ∉ G x := by
    intro x e
    exact b.triangle x (b.mono e) (b.mono e) (b.mono e)
  have q : Quiet G Iᶜ := by
    intro x i y j h
    obtain ⟨u,a,m⟩ := L.touches b.flipG (ir x) (mem_compl.mp i)
    obtain ⟨v,c,o⟩ := L.touches b.flipG (ir y) (mem_compl.mp j)
    apply b.exclusion L a c
    intro z e
    apply mem_twoSteps.mpr
    exact b.join (y:=y) ⟨x,b.mono (b.flipG m),b.mono (b.flipG h)⟩
      ⟨v,b.mono o,b.mono (b.flipG e)⟩
  have a := L.2 _ q
  rw [card_compl] at a
  omega

#print axioms Band.preserve
#print axioms Band.half

end Cerny154
