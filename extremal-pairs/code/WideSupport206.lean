/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideSwap206

/-!
# A missing endpoint cannot be the sole uncovered vertex
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w : Q}

theorem V.transport [Finite Q] (a : B.Along x y) : T.V x ↔ T.V y :=
  ⟨fun m ↦ m.move a,fun m ↦ m.move a.symm⟩

theorem V.implies [Finite Q] (r : B.Ring x y z w) (vx : T.V x) (vy : T.V y) :
    T.V z ∧ T.V w := by
  rcases r.sides with l|l
  · exact ⟨vx.move l.1,vy.move l.2⟩
  · exact ⟨vy.move l.2,vx.move l.1⟩

theorem V.either [Finite Q] (r : B.Ring x y z w) (vx : T.V x ∨ T.V y) :
    T.V z ∨ T.V w := by
  rcases r.sides with l|l
  · exact vx.imp (fun h ↦ h.move l.1) (fun h ↦ h.move l.2)
  · exact vx.symm.imp (fun h ↦ h.move l.2) (fun h ↦ h.move l.1)

theorem V.balanced [Finite Q] (r : B.Ring x y z w) (e : T.V x ↔ T.V y) : T.V z ↔ T.V w := by
  rcases r.sides with l|l
  · exact (V.transport l.1).symm.trans (e.trans (V.transport l.2))
  exact (V.transport l.2).symm.trans (e.symm.trans (V.transport l.1))

theorem V.force [Fintype Q] (T : B.Tail)
    (pull : ∀ x y, (T.V (B.F x) ↔ T.V (B.F y)) → (T.V x ↔ T.V y)) (x : Q) : T.V x := by
  by_cases ne : T.a = x
  · subst x
    exact T.va
  obtain ⟨z,w,r,s⟩ := B.has_start ne
  obtain ⟨k,m⟩ := s.merge
  have e (i : ℕ) (u v : Q) (eq : B.F^[i] u = B.F^[i] v) : T.V u ↔ T.V v := by
    induction i generalizing u v with
    | zero => rw [show u = v from eq]
    | succ i ih => exact pull _ _ (ih (B.F u) (B.F v) eq)
  exact (V.balanced r.symm (e k z w m)).mp T.va

theorem Swap.exposed [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (r : T.K (B.F x) (B.F y)) (nx : ¬T.V x) : Match x y T.b T.d := by
  by_contra bad
  exact nx ⟨y,h.liftK n r bad⟩

theorem Swap.bOff [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (b : ¬T.V T.b) (r : T.K T.a z) (zh : z ≠ T.h) : z = T.c := by
  obtain ⟨w,e⟩ := h.preimage zh
  have p : T.K (B.F T.b) (B.F w) := by rwa [h.au,e]
  rcases h.exposed n p b with ⟨_,l⟩|⟨l,_⟩
  · exact e.symm.trans ((congrArg B.F l).trans (T.fall_d n))
  exact (T.bd n l).elim

theorem Swap.dOff [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (d : ¬T.V T.d) (r : T.K T.c z) (zh : z ≠ T.h) : z = T.a := by
  obtain ⟨w,e⟩ := h.preimage zh
  have p : T.K (B.F T.d) (B.F w) := by rwa [T.fall_d n,e]
  rcases h.exposed n p d with ⟨l,_⟩|⟨_,l⟩
  · exact (T.bd n l.symm).elim
  exact e.symm.trans ((congrArg B.F l).trans h.au)

theorem Swap.either [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) :
    T.V T.b ∨ T.V T.d := by
  by_contra out
  have b : ¬ T.V T.b := fun g ↦ out (.inl g)
  have d : ¬ T.V T.d := fun g ↦ out (.inr g)
  have three := h.three n
  have e : T.e = T.h ∧ T.V T.e := by
    rcases h.one n with (g|g)|(g|g)
    · refine ⟨Classical.byContradiction fun ne ↦ ?_,_,g.flip⟩
      exact T.unequal three (by decide : 1 < 3) (h.bOff n b g ne).symm
    · exact (out (V.either g.symm (.inl T.va))).elim
    · refine ⟨Classical.byContradiction fun ne ↦ ?_,_,g.flip⟩
      exact T.a_ne (by decide : 0 < 3) three (h.dOff n d g ne).symm
    exact (out (V.either g.symm (.inl T.vc))).elim
  have tt : T.t = 3 := (T.inj three le_rfl e.1).symm
  have toggle (z : Q) : T.V (B.F z) ↔ ¬ T.V z := by
    rcases h.all z with rfl|⟨i,hi,rfl⟩
    · rw [T.prev]
      exact iff_of_false b (not_not.mpr T.va)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · change T.V (B.F T.b) ↔ ¬ T.V T.b
      rw [h.au]
      exact iff_of_true T.va b
    · rw [T.step T.pos]
      exact iff_of_false b (not_not.mpr T.vc)
    · rw [T.step (show 1 < T.t from T.two n)]
      exact iff_of_true T.vc d
    · rw [T.step (show 2 < T.t from three)]
      exact iff_of_false d (not_not.mpr e.2)
  apply b (V.force T _ T.b)
  intro x y l
  rw [toggle,toggle,not_iff_not] at l
  exact l

theorem Swap.notAlmost [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (b : ¬T.V T.b) (all : ∀ x, x ≠ T.b → T.V x) : False := by
  have fixed (k : ℕ) : B.turn k T.b = T.b := by
    by_contra ne
    exact b ((all _ ne).move (show B.Along T.b (B.turn k T.b) from ⟨k,rfl⟩).symm)
  have S (y : Q) (p : B.Along y T.d) : T.L T.b y := by
    obtain ⟨k,e⟩ := p.symm
    exact ⟨k,.inl ⟨fixed k,e⟩⟩
  have bc : T.L T.b T.c := by
    rcases (all _ (T.bd n).symm).cases with a|c
    · have pre : T.L (B.F T.b) (B.F T.c) := by rw [h.au,T.coll]; exact (S _ a).flip
      have diff : ¬ Match (B.F T.b) (B.F T.c) T.b T.d := by
        rw [h.au,T.coll]
        exact fun m ↦ m.left.elim h.ab (T.a_ne (by decide) (T.two n))
      exact (h.liftL n pre diff).resolve_left fun r ↦ b ⟨_,r⟩
    exact S _ c
  have pre : T.L (B.F T.a) (B.F T.d) := by rwa [T.prev,T.fall_d n]
  have diff : ¬ Match (B.F T.a) (B.F T.d) T.b T.d := by
    rw [T.prev,T.fall_d n]
    exact fun m ↦ m.right.elim T.bc.symm (T.cd n)
  rcases h.liftL n pre diff with g|g
  · have dh := T.unequal le_rfl (show 2 < T.t from h.three n)
    exact T.cd n (h.bOff n b g dh).symm
  exact b (V.implies g.symm T.va (all _ (T.bd n).symm)).1

end Dial.Tail

#print axioms Dial.Tail.Swap.either
#print axioms Dial.Tail.Swap.notAlmost

end Cerny206.Wide
