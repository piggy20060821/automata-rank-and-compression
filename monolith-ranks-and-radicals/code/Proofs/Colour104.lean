/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LinearDesign104

/-!
# Transversal or constant colourings of a linear family
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Design

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {D : Finset (Finset Q)}
  {r k : ℕ} {f : Q → Q}

def colours (f : Q → Q) : Finset Q := univ.image f

def cell (f : Q → Q) (y : Q) := univ.filter (fun x ↦ f x = y)

def live (D : Finset (Finset Q)) (f : Q → Q) :=
  D.filter (fun E ↦ 1 < (E.image f).card)

def mono (D : Finset (Finset Q)) (f : Q → Q) (y : Q) :=
  D.filter (fun E ↦ E ⊆ cell f y)

structure Colour (D : Finset (Finset Q)) (r : ℕ) (f : Q → Q) : Prop where
  hr : 3 ≤ r
  rank : (colours f).card = r
  test : ∀ E ∈ D, 1 < (E.image f).card → E.image f = colours f

@[simp] theorem mem_cell {x y : Q} : x ∈ cell f y ↔ f x = y := by simp [cell]

theorem mem_colours {x : Q} : x ∈ colours f ↔ ∃ z, f z = x := by simp [colours]

omit [Fintype Q] in
theorem mem_live {E : Finset Q} :
    E ∈ live D f ↔ E ∈ D ∧ 1 < (E.image f).card := mem_filter

theorem mem_mono {E : Finset Q} {y : Q} :
    E ∈ mono D f y ↔ E ∈ D ∧ E ⊆ cell f y := mem_filter

theorem cell_sum (f : Q → Q) : ∑ y ∈ colours f, (cell f y).card = Fintype.card Q := by
  calc
    _ = ∑ y ∈ colours f, ∑ x : Q, if f x = y then 1 else (0 : ℕ) := by
      simp [sum_boole,cell]
    _ = ∑ x : Q, ∑ y ∈ colours f, if f x = y then 1 else (0 : ℕ) := sum_comm
    _ = _ := by
      have i (x : Q) : f x ∈ colours f := mem_colours.mpr ⟨x,rfl⟩
      simp [i]

theorem Colour.short (c : Colour D r f) (small : Fintype.card Q < r*r) :
    ∃ y ∈ colours f, (cell f y).card < r := by
  by_contra! b
  have a : ∑ _y ∈ colours f, r ≤ ∑ y ∈ colours f, (cell f y).card := sum_le_sum b
  rw [cell_sum,sum_const,nsmul_eq_mul,Nat.cast_id,c.rank] at a
  exact small.not_ge a

theorem Colour.one (c : Colour D r f) (l : Linear D r) {E : Finset Q}
    (he : E ∈ live D f) {y : Q} (hy : y ∈ colours f) :
    (cell f y ∩ E).card = 1 := by
  obtain ⟨d,h⟩ := mem_live.mp he
  have e := c.test E d h
  have yE : y ∈ E.image f := e.symm ▸ hy
  obtain ⟨x,hx,xv⟩ := mem_image.mp yE
  have inj : Set.InjOn f ↑E := card_image_iff.mp (by rw [e,c.rank,l.uniform _ d])
  apply le_antisymm
  · apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨u,v⟩ := mem_inter.mp ha
    obtain ⟨s,t⟩ := mem_inter.mp hb
    exact inj v t ((mem_cell.mp u).trans (mem_cell.mp s).symm)
  exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_cell.mpr xv,hx⟩⟩

theorem dead {E : Finset Q} (he : E ∈ D) (b : E ∉ live D f)
    {x : Q} (hx : x ∈ E) : E ⊆ cell f (f x) := by
  have small : (E.image f).card ≤ 1 := le_of_not_gt (fun p ↦ b (mem_live.mpr ⟨he,p⟩))
  intro z hz
  exact mem_cell.mpr (card_le_one.mp small _ (mem_image_of_mem f hz) _ (mem_image_of_mem f hx))

theorem notLive {E : Finset Q} {y : Q} (m : E ∈ mono D f y) : E ∉ live D f := by
  intro h
  apply (mem_live.mp h).2.not_ge
  apply card_le_one.mpr
  intro x hx z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  exact (mem_cell.mp ((mem_mono.mp m).2 ha)).trans (mem_cell.mp ((mem_mono.mp m).2 hb)).symm

theorem partition_le (D : Finset (Finset Q)) (f : Q → Q) (y : Q) :
    (live D f).card + (mono D f y).card ≤ D.card := by
  have dis : Disjoint (live D f) (mono D f y) :=
    disjoint_left.mpr (fun _ h e ↦ notLive e h)
  rw [← card_union_of_disjoint dis]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem Colour.count (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    {y : Q} (hy : y ∈ colours f) :
    (cell f y).card * k = (live D f).card + (mono D f y).card * r := by
  have term (E) (he : E ∈ D) : (cell f y ∩ E).card =
      (if 1 < (E.image f).card then 1 else 0) + (if E ⊆ cell f y then r else 0) := by
    by_cases h : 1 < (E.image f).card
    · have a : E ∈ live D f := mem_live.mpr ⟨he,h⟩
      have n : ¬ E ⊆ cell f y := fun b ↦ notLive (mem_mono.mpr ⟨he,b⟩) a
      rw [c.one l a hy,ite_eq_left h,ite_eq_right n,add_zero]
    rw [ite_eq_right h,zero_add]
    by_cases m : E ⊆ cell f y
    · rw [ite_eq_left m,inter_eq_right.mpr m,l.uniform _ he]
    rw [ite_eq_right m]
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx⟩
    obtain ⟨a,b⟩ := mem_inter.mp hx
    have q := dead he (show E ∉ live D f from fun u ↦ h (mem_live.mp u).2) b
    rw [mem_cell.mp a] at q
    exact m q
  rw [← g.sum, sum_congr rfl term, sum_add_distrib, ← sum_filter, ← sum_filter]
  simp [live,mono]

theorem Colour.short_bound (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    {y : Q} (hy : y ∈ colours f) (s : (cell f y).card < r) :
    (mono D f y).card = 0 ∧ k*r+(cell f y).card ≤ Fintype.card Q+k := by
  have m (E) (he : E ∈ D) (p : E ⊆ cell f y) : False := by
    have a := card_le_card p
    rw [l.uniform E he] at a
    exact s.not_ge a
  constructor
  · apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨E,q⟩
    exact m E (mem_mono.mp q).1 (mem_mono.mp q).2
  obtain ⟨x,hx⟩ := mem_colours.mp hy
  apply l.independent g (B := cell f y) ⟨x,mem_cell.mpr hx⟩
  intro E he
  by_cases p : E ∈ live D f
  · exact (c.one l p hy).le
  apply le_of_not_gt
  intro b
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (cell f y ∩ E).card)
  obtain ⟨u,v⟩ := mem_inter.mp hz
  have a := dead he p v
  rw [mem_cell.mp u] at a
  exact m E he a

end Design

end Cerny104
