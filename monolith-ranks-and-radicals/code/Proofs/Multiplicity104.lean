/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Colour104

/-!
# A colour cannot contain two minimum images below the square threshold
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Design

private theorem midArithmetic {r k m a t d : ℕ}
    (hk : 2 ≤ k) (p : 2 ≤ m) (q : m ≤ r)
    (cover : 2*r*m+m ≤ 2*a+m*m)
    (count : a*k=t+m*r) (size : t+m ≤ d) (ds : d < k*r) : False := by
  have pos : 2*k*r + 2*m*r + k*(m*m) ≤ k*(2*r*m+m) + 2*m := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le q
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf
    omega
  linarith only [Nat.mul_le_mul_left k cover, count, size, ds, pos]

private theorem halfArithmetic {r k s t : ℕ}
    (hr : 3 ≤ r) (hk : 2 ≤ k) (nr : s+1=r)
    (b : s*k+1 ≤ s+t) : k*r ≤ 2*t := by
  have p : 2*s+k*r ≤ 2*(s*k+1) := by
    subst r
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
    ring_nf
    omega
  omega

variable {Q : Type*} [DecidableEq Q] [Fintype Q] {D : Finset (Finset Q)}
  {r k : ℕ} {f : Q → Q}

omit [Fintype Q] in
theorem Linear.restrict (l : Linear D r) {T} (p : T ⊆ D) : Linear T r :=
  ⟨fun E h ↦ l.uniform E (p h),fun E e F j ↦ l.thin E (p e) F (p j)⟩

theorem Linear.tight (l : Linear D r) (g : Regular D k) (hk : 2 ≤ k)
    (s : Fintype.card Q < r*r) : D.card < k*r := by
  apply Nat.lt_of_mul_lt_mul_right (a := r)
  rw [l.balance g]
  linarith only [Nat.mul_lt_mul_of_pos_right s (by omega : 0 < k)]

theorem Colour.notMiddle (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (s : Fintype.card Q < r*r) {y : Q} (hy : y ∈ colours f)
    (m : 2 ≤ (mono D f y).card) : r < (mono D f y).card := by
  have a := l.restrict (show mono D f y ⊆ D from filter_subset _ _)
  have b := a.cover (cell f y) (fun _ h ↦ (mem_mono.mp h).2)
  exact lt_of_not_ge (fun p ↦ midArithmetic hk m p b (c.count l g hy)
    (partition_le D f y) (l.tight g hk s))

theorem Linear.bigCell (l : Linear D r) {y : Q} (m : r ≤ (mono D f y).card) :
    r*r+r ≤ 2*(cell f y).card := by
  obtain ⟨T,p,t⟩ := exists_subset_card_eq m
  have a := l.restrict (p.trans (show mono D f y ⊆ D from filter_subset _ _))
  have b := a.cover (cell f y) (fun _ h ↦ (mem_mono.mp (p h)).2)
  rw [t] at b
  linarith only [b]

private theorem Colour.noOthers (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (s : Fintype.card Q < r*r) {y : Q} (m : r < (mono D f y).card)
    {z : Q} (hz : z ∈ colours f) (ny : z ≠ y) : (mono D f z).card = 0 := by
  have small : (mono D f z).card ≤ 1 := by
    by_contra! h
    have a := l.bigCell m.le
    have b := l.bigCell (c.notMiddle l g hk s hz h).le
    have dj : Disjoint (cell f z) (cell f y) := by
      refine disjoint_left.mpr fun _ x q ↦ ?_
      exact ny ((mem_cell.mp x).symm.trans (mem_cell.mp q))
    have u := (cell f z ∪ cell f y).card_le_univ
    rw [card_union_of_disjoint dj] at u
    omega
  by_contra b
  have e : (mono D f z).card = 1 := by omega
  obtain ⟨E,h⟩ := card_pos.mp (show 0 < (mono D f z).card by omega)
  obtain ⟨v,q⟩ := mem_mono.mp h
  have inc := card_le_card q
  rw [l.uniform _ v] at inc
  have t := c.count l g hz
  rw [e,one_mul] at t
  have d := l.tight g hk s
  rw [mul_comm k] at d
  have u := partition_le D f y
  have a := Nat.mul_le_mul_right k inc
  omega

private theorem Colour.manyLive (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (s : Fintype.card Q < r*r) {y : Q} (hy : y ∈ colours f)
    (m : r < (mono D f y).card) (nt : (live D f).Nonempty) :
    k*r ≤ 2*(live D f).card := by
  obtain ⟨E,h⟩ := nt
  let B := E \ cell f y
  have rB : B.card+1 = r := by
    have q := card_sdiff_add_card_inter E (cell f y)
    rw [inter_comm, c.one l h hy, l.uniform _ (mem_live.mp h).1] at q
    exact q
  have a : ∀ X ∈ D, (B ∩ X).Nonempty → X ∈ live D f := by
    rintro X hx ⟨x,hx'⟩
    obtain ⟨u,v⟩ := mem_inter.mp hx'
    by_contra no
    have z : f x ≠ y := fun eq ↦ (mem_sdiff.mp u).2 (mem_cell.mpr eq)
    have j := c.noOthers l g hk s m (mem_colours.mpr ⟨x,rfl⟩) z
    have nn : 0 < (mono D f (f x)).card :=
      card_pos.mpr ⟨X,mem_mono.mpr ⟨hx,dead hx no v⟩⟩
    omega
  exact halfArithmetic c.hr hk rB (l.mainAndOthers g (filter_subset _ _) h sdiff_subset a)

theorem Colour.atMostOne (c : Colour D r f) (l : Linear D r) (g : Regular D k)
    (hk : 2 ≤ k) (s : Fintype.card Q < r*r) (nt : (live D f).Nonempty)
    {y : Q} (hy : y ∈ colours f) : (mono D f y).card ≤ 1 := by
  by_contra! b
  have m := c.notMiddle l g hk s hy b
  have h := c.manyLive l g hk s hy m nt
  have low : ∀ z ∈ (colours f).erase y, r ≤ 2*(cell f z).card := by
    intro z hz
    have a := c.count l g (mem_erase.mp hz).2
    rw [c.noOthers l g hk s m (mem_erase.mp hz).2 (mem_erase.mp hz).1,zero_mul,add_zero] at a
    apply Nat.le_of_mul_le_mul_right (c := k) _ (by omega)
    linarith only [a,h]
  have sum : (∑ _z ∈ (colours f).erase y, r) ≤
      ∑ z ∈ (colours f).erase y, 2*(cell f z).card := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at sum
  have n := sum_erase_add (colours f) (fun z ↦ (cell f z).card) hy
  rw [cell_sum] at n
  have sz := card_erase_add_one hy
  rw [c.rank] at sz
  linarith only [sum,n,congrArg (· * r) sz,l.bigCell m.le,s]

end Design

end Cerny104
