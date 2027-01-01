/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideRotate206

/-!
# The two-cycle branch and the two last-block pullbacks
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w : Q}

/-- If a is not the duplicate then the periodic part is a two-cycle. -/
def Swap (T : B.Tail) := T.a ≠ T.b

/-- The last block, containing the kernel pair of F. -/
abbrev K (T : B.Tail) (x y : Q) := B.Ring T.a T.c x y

/-- The next-to-last block in the two-cycle branch. -/
abbrev L (T : B.Tail) (x y : Q) := B.Ring T.b T.d x y

/-- Nonisolated vertices of the final block. -/
def V (T : B.Tail) (x : Q) : Prop := ∃ y, T.K x y

/-- At most one neighbor in the last block. -/
def Leaf (T : B.Tail) (x : Q) : Prop := ∀ ⦃y z⦄, T.K x y → T.K x z → y = z

theorem lastEdge (T : B.Tail) : T.K T.a T.c := B.ring_refl _ _

theorem va (T : B.Tail) : T.V T.a := ⟨_,T.lastEdge⟩
theorem vc (T : B.Tail) : T.V T.c := ⟨_,T.lastEdge.flip⟩

theorem V.move (m : T.V x) (h : B.Along x y) : T.V y := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨v,e⟩ := m
  exact ⟨_,e.turn k⟩

theorem V.cases (m : T.V x) : B.Along T.a x ∨ B.Along T.c x := by
  obtain ⟨v,e⟩ := m
  exact e.sides.imp And.left And.right

theorem Leaf.move [Finite Q] (l : T.Leaf x) (h : B.Along x y) : T.Leaf y := by
  obtain ⟨k,e⟩ := h.symm
  intro z w g f
  have gz := g.turn k
  have fw := f.turn k
  rw [e] at gz fw
  exact B.turn_inj k (l gz fw)

theorem Swap.ab (h : T.Swap) : T.a ≠ T.b := h

theorem Swap.au (h : T.Swap) : B.F T.b = T.a := by
  rcases T.cases_core with e|e
  · exact (h e.1).elim
  exact e.2.1

theorem Swap.all [Finite Q] (h : T.Swap) (x : Q) :
    x = T.a ∨ ∃ i ≤ T.t, x = T.p i := by
  rcases T.split x with px|⟨i,_,hi,e⟩
  · rcases T.cases_core with e|e
    · exact (h e.1).elim
    rcases e.2.2 x px with l|l
    · exact .inl l
    exact .inr ⟨0,Nat.zero_le _,l⟩
  exact .inr ⟨i,hi,e⟩

theorem Swap.three [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) : 3 ≤ T.t := by
  by_contra! t
  obtain ⟨x,xa,xb,xc,xd⟩ := extra n T.a T.b T.c T.d
  obtain ⟨i,hi,e⟩ := (h.all x).resolve_left xa
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact xb e
  · exact xc e
  · exact xd e

theorem Swap.pre_a [Finite Q] (h : T.Swap) (e : B.F x = T.a) : x = T.b := by
  by_contra ne
  have g := (B.same_kernel ne (e.trans h.au.symm) T.ac T.pair).map B.F
  rw [e,T.prev,T.coll] at g
  exact g.left.elim h.ab h.ab

theorem Swap.preimage [Finite Q] (h : T.Swap) (ne : x ≠ T.h) : ∃ z, B.F z = x := by
  rcases h.all x with rfl | ⟨i,hi,rfl⟩
  · exact ⟨_,h.au⟩
  rcases hi.eq_or_lt with eq|lt
  · exact (ne (congrArg T.p eq)).elim
  exact ⟨_,T.step lt⟩

theorem Swap.second [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    B.Start T.b T.d := by
  obtain ⟨z,w,s,m⟩ := T.first.second n T.pair
  apply s.replace
  rcases m with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨h.pre_a l,T.pre_c n r⟩
  · exact .inr ⟨T.pre_c n l,h.pre_a r⟩

theorem Swap.second_map [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    Match (B.F T.b) (B.F T.d) T.a T.c := .inl ⟨h.au,T.fall_d n⟩

theorem Swap.disjoint [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (g : T.K x y) (r : T.L x y) : False := by
  have lt := (h.second n).lower r
  rw [h.au,T.fall_d n] at lt
  exact (T.first.upper g).not_gt lt

theorem Swap.miss [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    ¬ T.K T.b T.d := fun g ↦ h.disjoint n g (B.ring_refl _ _)

theorem Swap.liftK [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (g : T.K (B.F x) (B.F y)) (diff : ¬Match x y T.b T.d) : T.K x y :=
  T.first.pullBack T.pair (h.second n) (h.second_map n) g diff

theorem Swap.block [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) (ne : x ≠ y) :
    T.K x y ∨ T.L x y ↔ B.d x y ≤ B.d T.b T.d :=
  T.first.lastTwo T.pair (h.second n) (h.second_map n) ne

theorem Swap.enter [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (g : T.L (B.F x) (B.F y)) (outside : ¬(T.K x y ∨ T.L x y)) :
    B.Start x y ∧ Match (B.F x) (B.F y) T.b T.d := by
  have ne : x ≠ y := fun eq ↦ g.ne (T.bd n) (congrArg B.F eq)
  exact (h.second n).entry ((h.second n).upper g)
    (lt_of_not_ge fun e ↦ outside ((h.block n ne).mpr e))

theorem Swap.liftL [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (g : T.L (B.F x) (B.F y)) (diff : ¬Match (B.F x) (B.F y) T.b T.d) :
    T.K x y ∨ T.L x y := by
  by_contra out
  exact diff (h.enter n g out).2

theorem Swap.one [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    (T.K T.a T.e ∨ T.L T.a T.e) ∨ T.K T.c T.e ∨ T.L T.c T.e := by
  by_contra bad
  have l : T.L (B.F T.a) (B.F T.e) := by
    rw [T.prev,T.step (show 2 < T.t from h.three n)]
    exact B.ring_refl _ _
  have r : T.L (B.F T.c) (B.F T.e) := by
    rw [← T.pair]
    exact l
  have s := (h.enter n l fun m ↦ bad (.inl m)).1
  have t := (h.enter n r fun m ↦ bad (.inr m)).1
  have e := s.inject t (by rw [T.pair])
  exact e.left.elim T.ac (T.a_ne (by decide : 0 < 3) (h.three n))

theorem Swap.third [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (ne : x ≠ y) (outside : ¬(T.K x y ∨ T.L x y)) : B.Start T.a T.e ∨ B.Start T.c T.e := by
  obtain ⟨p,q,r,s⟩ := B.has_start ne
  have hi := (lt_of_not_ge fun e ↦ outside ((h.block n ne).mpr e)).trans_le (s.upper r.symm)
  obtain ⟨z,w,start,m⟩ := s.above (h.second n) hi
  have aux (z w : Q) (s : B.Start z w) (l : B.F z = T.b) (r : B.F w = T.d) :
      B.Start T.a T.e ∨ B.Start T.c T.e := by
    rw [T.lift (by decide : 0 < 2) (h.three n) r] at s
    rcases T.pre_b l with eq | eq
    · rw [eq] at s
      exact .inl s
    rw [eq] at s
    exact .inr s
  rcases m with ⟨l,r⟩|⟨l,r⟩
  · exact aux _ _ start l r
  · exact aux _ _ start.flip r l

end Dial.Tail

#print axioms Dial.Tail.Swap.one
#print axioms Dial.Tail.Swap.third

end Cerny206.Wide
