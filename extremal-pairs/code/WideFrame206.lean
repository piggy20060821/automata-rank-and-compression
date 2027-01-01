/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideThin206

/-!
# The unique outer edge excludes simultaneous neighbors
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w r s : Q}

/-- The fourth tail point, used only with a lower bound on the depth. -/
abbrev v (T : B.Tail) := T.p 4

theorem Frame.vs (f : T.Frame s r) : T.V s := ⟨_,f.sh⟩
theorem Frame.vh (f : T.Frame s r) : T.V T.h := ⟨_,f.sh.flip⟩

theorem Frame.same [Finite Q] (f : T.Frame s r) : ¬ B.Along T.b T.d := by
  intro l
  have m : B.Along s r := by
    rcases f.keys with ⟨e,g⟩|⟨e,g⟩
    · rwa [e,g]
    rw [e,g]
    exact l.symm
  exact f.out (f.vs.move m)

theorem Frame.edge (f : T.Frame s r) : T.L s r := ⟨0,f.keys.back⟩

theorem Frame.noIn [Finite Q] (f : T.Frame s r) (vx : T.V x) (vy : T.V y) :
    ¬ T.L x y := fun g ↦ f.out (V.implies (g.symm.trans f.edge) vx vy).2

theorem Frame.needs [Finite Q] (f : T.Frame s r) (g : T.L x y) : T.V x ∨ T.V y :=
  V.either (f.edge.symm.trans g) (.inl f.vs)

theorem Frame.eOut [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : ¬ T.V T.e := by
  intro e
  exact (g.partner h n).elim (f.noIn T.va e) (f.noIn T.vc e)

theorem Frame.third [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : B.Start T.a T.e ∨ B.Start T.c T.e := by
  have sa : s ≠ T.a := by
    rcases f.keys.left with rfl|rfl
    · exact h.ab.symm
    exact (T.a_ne (by decide) (T.two n)).symm
  have sc : s ≠ T.c := by
    rcases f.keys.left with rfl|rfl
    · exact T.bc
    exact (T.cd n).symm
  exact h.third n sa.symm fun m ↦ m.elim
    (fun as' ↦ sc (g.1 as' T.lastEdge)) (f.noIn T.va f.vs)

theorem Frame.noBoth [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) (ax : T.L T.a x) (cx : T.L T.c x) : False := by
  have ae : T.L T.a T.e ∧ T.L T.c T.e := by
    rcases g.partner h n with r|r
    · exact ⟨r,(ax.transfer r cx.flip f.same).flip⟩
    exact ⟨(cx.transfer r ax.flip f.same).flip,r⟩
  have sep : ¬ (T.e = T.b ∨ T.e = T.d) := fun m ↦
    m.elim (T.unequal (h.three n) (by decide : 0 < 3)).symm
      (T.unequal (h.three n) (by decide : 2 < 3)).symm
  rcases f.third g h n with l|l
  · exact sep (l.unique (h.second n) ae.1.symm).right
  exact sep (l.unique (h.second n) ae.2.symm).right

theorem Swap.noOdd [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q)
    (rp : r = T.b ∨ r = T.d) : ¬ B.Start r T.e := by
  intro start
  have e := T.step (show 2 < T.t from h.three n)
  have q : B.F r = T.a ∨ B.F r = T.c := by
    rcases rp with rfl|rfl
    · exact .inl h.au
    exact .inr (T.fall_d n)
  have nr : B.F r ≠ B.F T.e := by
    rw [e]
    exact q.elim (fun m ↦ m.symm ▸ T.a_ne (by decide) (T.two n))
      (fun m ↦ m.symm ▸ T.cd n)
  have a := start.next nr
  rw [e] at a
  have b : B.F (B.F r) = T.b := by
    rcases q with l|l
    · rw [l,T.prev]
    rw [l,T.coll]
  have ne : B.F (B.F r) ≠ B.F T.d := by rw [b,T.fall_d n]; exact T.bc
  have t := a.next ne
  rw [b,T.fall_d n] at t
  have u := t.next (by rw [h.au,T.coll]; exact h.ab)
  rw [h.au,T.coll] at u
  exact (B.peri_no_start T.core T.zero).not_gt u

theorem Frame.long [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : 5 ≤ T.t := by
  have eo := f.eOut g h n
  have t := h.three n
  by_contra! bad
  have top : T.t = 4 := by
    by_contra neq
    have eq : T.e = T.h := congrArg T.p (by omega : 3 = T.t)
    exact eo (eq.symm ▸ f.vh)
  have range' (x : Q) (no : ¬ T.V x) : x = r ∨ x = T.e := by
    have off : x ≠ T.a := fun e ↦ no (e.symm ▸ T.va)
    obtain ⟨i,hi,eq⟩ := (h.all x).resolve_left off
    have alt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = T.t := by omega
    rcases alt with rfl|rfl|rfl|rfl|e
    · rcases f.keys with ⟨sb,_⟩|⟨_,rb⟩
      · exact (no ((eq.trans sb.symm).symm ▸ f.vs)).elim
      exact .inl (eq.trans rb.symm)
    · exact (no (eq.symm ▸ T.vc)).elim
    · rcases f.keys with ⟨_,rd⟩|⟨sd,_⟩
      · exact .inl (eq.trans rd.symm)
      exact (no ((eq.trans sd.symm).symm ▸ f.vs)).elim
    · exact .inr eq
    exact (no ((eq.trans (congrArg T.p e)).symm ▸ f.vh)).elim
  have re : r ≠ T.e := by
    intro eq
    have ee := f.keys.right
    rw [eq] at ee
    exact ee.elim (T.unequal t (by decide : 0 < 3)).symm
      (T.unequal t (by decide : 2 < 3)).symm
  obtain ⟨x,y,p,l⟩ := B.has_start re
  have o (v : T.V x ∨ T.V y) := (V.either p.symm v).elim f.out eo
  rcases range' x (fun v ↦ o (.inl v)) with rfl|rfl <;>
    rcases range' y (fun v ↦ o (.inr v)) with rfl|rfl
  · exact l.ne rfl
  · exact h.noOdd n f.keys.right l
  · exact h.noOdd n f.keys.right l.flip
  exact l.ne rfl

theorem Frame.fourOut [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : ¬ T.V T.v := by
  intro v
  have five := f.long g h n
  have four : 4 ≤ T.t := by omega
  rcases f.cover _ v with a|c|e|hi
  · exact T.a_ne (by decide) four a.symm
  · exact T.unequal four (by decide : 1 < 4) c.symm
  · rcases f.keys.left with sb|sd
    · exact T.unequal four (by decide : 0 < 4) (e.trans sb).symm
    exact T.unequal four (by decide : 2 < 4) (e.trans sd).symm
  exact T.unequal le_rfl five hi

end Dial.Tail

#print axioms Dial.Tail.Frame.noBoth
#print axioms Dial.Tail.Frame.fourOut

end Cerny206.Wide
