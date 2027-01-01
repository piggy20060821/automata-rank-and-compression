/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideOrbit206

/-!
# The final two blocks and their unique joining pair
-/

@[expose] public section

namespace Cerny206.Wide

open Function Finset

variable {Q : Type*}

theorem extra [Fintype Q] (n : 5 ≤ Fintype.card Q) (x y z w : Q) :
    ∃ v, v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ w := by
  classical
  have bound : ({x,y,z,w} : Finset Q).card ≤ 4 := by
    have hx := card_insert_le x ({y,z,w} : Finset Q)
    have hy := card_insert_le y ({z,w} : Finset Q)
    have hz := card_insert_le z ({w} : Finset Q)
    have hw := card_singleton w
    omega
  obtain ⟨v,_,h⟩ := exists_mem_notMem_of_card_lt_card
    (bound.trans_lt (show 4 < (univ : Finset Q).card by rw [card_univ]; exact n))
  exact ⟨v, by simpa only [mem_insert,mem_singleton,not_or] using h⟩

namespace Dial

variable {B : Dial Q} {x y a b z w : Q}

theorem Ring.missing [Fintype Q] (n : 5 ≤ Fintype.card Q) (B : Dial Q) (a b : Q) :
    ∃ z w, z ≠ w ∧ ¬ B.Ring a b z w := by
  by_contra! all
  obtain ⟨c,ca,cb,_,_⟩ := extra n a b a b
  obtain ⟨d,da,db,dc,_⟩ := extra n a b c c
  have ab : B.Along a b := by
    by_contra g
    exact g ((all c a ca).together (all c b cb) g)
  exact dc ((B.ring_refl a b).third (all a d da.symm) (all a c ca.symm) ab db.symm cb.symm)

theorem Start.above [Finite Q] {x y : Q} (h : B.Start x y) (f : B.Start a b)
    (lt : B.d a b < B.d x y) :
    ∃ z w, B.Start z w ∧ Match (B.F z) (B.F w) a b := by
  rcases (h.previous f lt).eq_or_lt with eq|l
  · exact ⟨x,y,h,(B.sep f.ne eq).back⟩
  have ne := B.pair_pos.mp ((Nat.zero_le _).trans_lt l)
  exact (h.next ne).above f l
termination_by B.d x y
decreasing_by exact h

theorem Start.second [Fintype Q] (n : 5 ≤ Fintype.card Q)
    (f : B.Start a b) (e : B.F a = B.F b) :
    ∃ z w, B.Start z w ∧ Match (B.F z) (B.F w) a b := by
  obtain ⟨x,y,ne,g⟩ := Ring.missing n B a b
  have l : B.d a b < B.d x y := lt_of_not_ge (fun h ↦ g ((f.last e ne).mpr h))
  obtain ⟨z,w,r,s⟩ := B.has_start ne
  exact s.above f (l.trans_le (s.upper r.symm))

theorem Start.spans [Fintype Q] (s : ∀ x y, B.Start x y → B.Linked a b x y) :
    B.Spans a b := by
  intro x y
  by_cases ne : x = y
  · subst y
    exact B.linked_refl _ _ _
  obtain ⟨z,w,r,h⟩ := B.has_start ne
  exact (s z w h).move r.symm

theorem Start.pullBack [Finite Q] (f : B.Start a b) (e : B.F a = B.F b)
    (s : B.Start z w) (m : Match (B.F z) (B.F w) a b) (r : B.Ring a b (B.F x) (B.F y))
    (ex : ¬ Match x y z w) : B.Ring a b x y := by
  have ne : x ≠ y := fun g ↦ r.ne f.ne (congrArg B.F g)
  apply (f.last e ne).mpr
  exact le_of_not_gt fun lt ↦ ex (f.only s m (f.upper r) lt)

namespace Tail

variable (T : B.Tail)

/-- The second and third transient points, where the corresponding bounds hold. -/
abbrev d := T.p 2
abbrev e := T.p 3

theorem pre_b [Finite Q] (eq : B.F x = T.b) : x = T.a ∨ x = T.c := by
  by_cases g : x = T.a
  · exact .inl g
  exact (B.same_kernel g (eq.trans T.prev.symm) T.ac T.pair).left

theorem two [Fintype Q] (n : 5 ≤ Fintype.card Q) : 2 ≤ T.t := by
  have pos := T.pos
  obtain ⟨u,v,_,m⟩ := T.first.second n T.pair
  by_contra! l
  have t1 : T.c = T.h := congrArg T.p (show 1 = T.t by omega)
  rcases m with ⟨_,r⟩|⟨l,_⟩
  · exact T.omitTop v (r.trans t1)
  · exact T.omitTop u (l.trans t1)

theorem pre_c [Fintype Q] (n : 5 ≤ Fintype.card Q) (eq : B.F x = T.c) :
    x = T.d := T.lift (by decide : 0 < 1) (T.two n) eq

theorem fall_d [Fintype Q] (n : 5 ≤ Fintype.card Q) : B.F T.d = T.c :=
  T.step (T.two n)

theorem bd [Fintype Q] (n : 5 ≤ Fintype.card Q) : T.b ≠ T.d :=
  T.unequal (T.two n) (by decide)

theorem cd [Fintype Q] (n : 5 ≤ Fintype.card Q) : T.c ≠ T.d :=
  T.unequal (T.two n) (by decide)

theorem cover_small [Fintype Q] (n : 5 ≤ Fintype.card Q)
    (cov : ∀ x, ∃ i ≤ T.t, x = T.p i) : 4 ≤ T.t := by
  by_contra! l
  obtain ⟨x,h0,h1,h2,h3⟩ := extra n T.b T.c T.d T.e
  obtain ⟨i,hi,e⟩ := cov x
  have s : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases s with rfl | rfl | rfl | rfl
  · exact h0 e
  · exact h1 e
  · exact h2 e
  · exact h3 e

end Tail
end Dial

#print axioms Dial.Start.second
#print axioms Dial.Start.pullBack

end Cerny206.Wide
