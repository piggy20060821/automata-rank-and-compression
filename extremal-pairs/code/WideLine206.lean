/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideSpine206

/-!
# The last block contains a path or star through the entire relative tail
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y : Q}

/-- The relative map sends its tail to a fixed point. -/
def Still (T : B.Tail) := T.a = T.b

/-- The second block starts at the point of depth two and the tail endpoint. -/
def Line (T : B.Tail) := B.Start T.b T.d

/-- The alternative second block starts at depths one and two. -/
def Fan (T : B.Tail) := B.Start T.c T.d

abbrev Road (T : B.Tail) (x y : Q) := B.Ring T.b T.c x y

theorem Still.stays (h : T.Still) : B.F T.b = T.b := by
  have l := T.prev
  rwa [show T.a = T.b from h] at l

theorem Still.flat (h : T.Still) (px : x ∈ periodicPts B.F) : B.F x = x := by
  rcases T.cases_core with r|r
  · exact r.2 _ px
  · exact (r.1 h).elim

theorem Still.first (h : T.Still) : B.Start T.b T.c :=
  B.start_of_collision T.bc (h.stays.trans T.coll.symm)

theorem Still.alternatives [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    T.Line ∨ T.Fan := by
  obtain ⟨z,w,s,m⟩ := h.first.second n (h.stays.trans T.coll.symm)
  have aux (x y : Q) (a : B.Start x y) (l : B.F x = T.b) (r : B.F y = T.c) :
      T.Line ∨ T.Fan := by
    rw [T.pre_c n r] at a
    rcases T.pre_b l with e|e
    · rw [e,show T.a = T.b from h] at a
      exact .inl a
    rw [e] at a
    exact .inr a
  rcases m with ⟨l,r⟩ | ⟨l,r⟩
  · exact aux _ _ s l r
  · exact aux _ _ s.flip r l

theorem Still.other [Finite Q] (h : T.Still) (fx : B.F x = x) (ne : x ≠ T.b)
    (e : B.F y = x) : y = x := by
  by_contra bad
  have m := (B.same_kernel bad (e.trans fx.symm) T.bc (h.stays.trans T.coll.symm)).map B.F
  rw [fx,h.stays,T.coll] at m
  exact ne (m.right.elim id id)

theorem Still.in_tail [Finite Q] (h : T.Still) (s : B.Start x y) :
    ∃ i ≤ T.t, x = T.p i := by
  rcases T.split x with p | ⟨i,_,hi,e⟩
  · by_cases ne : x = T.b
    · exact ⟨0,Nat.zero_le _,ne⟩
    have fx := h.flat p
    obtain ⟨k,e⟩ := s.merge
    rw [iterate_fixed fx] at e
    apply (s.ne _).elim
    induction k with
    | zero => exact e
    | succ k ih =>
      rw [iterate_succ_apply'] at e
      exact ih (h.other fx ne e.symm).symm
  exact ⟨i,hi,e⟩

theorem Still.line_lift [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (g : T.Line)
    (r : T.Road (B.F x) (B.F y)) (e : ¬ Match x y T.b T.d) : T.Road x y :=
  h.first.pullBack (h.stays.trans T.coll.symm) g (.inl ⟨h.stays,T.fall_d n⟩) r e

theorem Still.fan_lift [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (g : T.Fan)
    (r : T.Road (B.F x) (B.F y)) (e : ¬ Match x y T.c T.d) : T.Road x y :=
  h.first.pullBack (h.stays.trans T.coll.symm) g (.inl ⟨T.coll,T.fall_d n⟩) r e

theorem Still.path [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (g : T.Line)
    {i : ℕ} (it : i < T.t) : T.Road (T.p i) (T.p (i+1)) := by
  induction i with
  | zero => exact B.ring_refl T.b T.c
  | succ i ih =>
    apply h.line_lift n g
    · rw [T.step (show i < T.t by omega),T.step it]
      exact ih (by omega)
    rintro (⟨l,_⟩|⟨_,r⟩)
    · exact T.unequal (by omega : i+1 ≤ T.t) (by omega : 0 < i+1) l.symm
    · exact T.unequal it (by omega : 0 < i+2) r.symm

theorem Still.star [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (g : T.Fan)
    {i : ℕ} (it : i < T.t) : T.Road T.b (T.p (i+1)) := by
  induction i with
  | zero => exact B.ring_refl T.b T.c
  | succ i ih =>
    apply h.fan_lift n g
    · rw [h.stays,T.step it]
      exact ih (by omega)
    intro m
    exact m.left.elim T.bc (T.bd n)

theorem Still.connected [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    B.Spans T.b T.c := by
  have link (i : ℕ) (it : i ≤ T.t) : B.Linked T.b T.c T.b (T.p i) := by
    induction i with
    | zero => exact B.linked_refl _ _ _
    | succ i ih =>
      rcases h.alternatives n with g|g
      · exact (ih (by omega)).trans (h.path n g it).linked
      · exact (h.star n g it).linked
  apply Start.spans
  intro x y s
  obtain ⟨i,hi,rfl⟩ := h.in_tail s
  obtain ⟨j,hj,rfl⟩ := h.in_tail s.flip
  exact (link i hi).symm.trans (link j hj)

end Dial.Tail

#print axioms Dial.Tail.Still.connected
#print axioms Dial.Tail.Still.path

end Cerny206.Wide
