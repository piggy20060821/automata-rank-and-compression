/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideFrame206

/-!
# Two last-block constraints exclude every matching size
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w r s : Q}

theorem Frame.lifts [Fintype Q] (f : T.Frame s r) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : T.L T.b T.v ∨ T.L T.d T.v := by
  have lt : 3 < T.t := by have := f.long g h n; omega
  have lift (z : Q) (m : T.L (B.F z) T.e) : T.L z T.v := by
    have l : T.L (B.F z) (B.F T.v) := by rwa [T.step lt]
    have diff : ¬ Match (B.F z) (B.F T.v) T.b T.d := by
      rw [T.step lt]
      exact fun p ↦ p.right.elim (T.unequal (h.three n) (by decide : 0 < 3)).symm
        (T.unequal (h.three n) (by decide : 2 < 3)).symm
    exact (h.liftL n l diff).resolve_left fun k ↦ f.fourOut g h n ⟨_,k.flip⟩
  rcases g.partner h n with a|c
  · exact .inl (lift T.b (by rwa [h.au]))
  exact .inr (lift T.d (by rwa [T.fall_d n]))

theorem Frame.bCase [Fintype Q] (f : T.Frame T.b T.d) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : False := by
  have v := f.fourOut g h n
  have five := f.long g h n
  have four : 4 ≤ T.t := by omega
  have bv := (f.lifts g h n).resolve_right fun p ↦ (f.needs p).elim f.out v
  have move (z : Q) (l : B.F z = T.b) : T.L z (T.p 5) := by
    have m : T.L (B.F z) (B.F (T.p 5)) := by
      rw [l,T.step (show 4 < T.t from five)]
      exact bv
    have ne : ¬ Match (B.F z) (B.F (T.p 5)) T.b T.d := by
      rw [T.step (show 4 < T.t from five)]
      exact fun p ↦ p.right.elim (T.unequal four (by decide : 0 < 4)).symm
        (T.unequal four (by decide : 2 < 4)).symm
    apply (h.liftL n m ne).resolve_left
    intro r
    rcases T.pre_b l with rfl|rfl
    · exact T.unequal five (by decide : 1 < 5) (g.1 T.lastEdge r)
    exact T.a_ne (by decide) five (g.2 T.lastEdge.flip r)
  exact f.noBoth g h n (move T.a T.prev) (move T.c T.coll)

theorem Frame.dCase [Fintype Q] (f : T.Frame T.d T.b) (g : T.Thin)
    (h : T.Swap) (n : 5 ≤ Fintype.card Q) : False := by
  have e := f.eOut g h n
  have v := f.fourOut g h n
  have five := f.long g h n
  have four : 4 ≤ T.t := by omega
  have dv := (f.lifts g h n).resolve_left fun p ↦ (f.needs p).elim f.out v
  have pre : T.L (B.F T.e) (B.F (T.p 5)) := by
    rw [T.step (show 2 < T.t from h.three n),T.step (show 4 < T.t from five)]
    exact dv
  have diff : ¬ Match (B.F T.e) (B.F (T.p 5)) T.b T.d := by
    rw [T.step (show 4 < T.t from five)]
    exact fun p ↦ p.right.elim (T.unequal four (by decide : 0 < 4)).symm
      (T.unequal four (by decide : 2 < 4)).symm
  have l := (h.liftL n pre diff).resolve_left fun k ↦ e ⟨_,k⟩
  have p5 := (f.needs l).resolve_left e
  have top : T.p 5 = T.h := by
    rcases f.cover _ p5 with a|c|d|m
    · exact (T.a_ne (by decide) five a.symm).elim
    · exact (T.unequal five (by decide : 1 < 5) c.symm).elim
    · exact (T.unequal five (by decide : 2 < 5) d.symm).elim
    exact m
  have t := T.inj five le_rfl top
  rw [top] at l
  have spread (x : Q) (z : T.L x T.e) : T.L T.d T.e := by
    have xc : B.Along T.d x := by
      rcases z.sides with a|a
      · exact (e (f.vs.move a.2)).elim
      exact a.2
    obtain ⟨w,m,ew⟩ := f.edge.migrate dv (T.unequal four (by decide : 0 < 4)) xc T.e
    have dW : T.L T.d w := by
      have outside : ¬ T.V w := fun q ↦ f.noIn (f.vs.move xc) q m
      have wa : w ≠ T.a := fun eq ↦ outside (eq.symm ▸ T.va)
      obtain ⟨i,it,eq⟩ := (h.all w).resolve_left wa
      have ii : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases ii with rfl|rfl|rfl|rfl|rfl|rfl
      · rw [eq]
        exact f.edge
      · exact (outside (eq.symm ▸ T.vc)).elim
      · exact (outside (eq.symm ▸ f.vs)).elim
      · exact (ew eq.symm).elim
      · rw [eq]
        exact dv
      exact (outside (eq.symm ▸ p5)).elim
    exact (m.transfer z dW.flip f.same).flip
  have de := spread T.h l.flip
  have force (x y : Q) (xe : T.L x T.e) (k : T.K x y) : T.L y T.e := by
    obtain ⟨i,u⟩ := de.symm.trans xe
    rcases u with ⟨dx,ee⟩|⟨eq,_⟩
    · have p := f.sh.turn i
      rw [dx] at p
      have q := l.flip.turn i
      rwa [ee,g.every _ p k] at q
    exact (e (f.vs.move ⟨i,eq⟩)).elim
  rcases g.partner h n with a|c
  · exact f.noBoth g h n a (force _ _ a T.lastEdge)
  exact f.noBoth g h n (force _ _ c T.lastEdge.flip) c

theorem Swap.noMatching [Fintype Q] (h : T.Swap) (n : 5 ≤ Fintype.card Q) : ¬ T.Thin := by
  intro g
  rcases g.frame h n with f|f
  · exact f.bCase g h n
  exact f.dCase g h n

end Dial.Tail

#print axioms Dial.Tail.Swap.noMatching

end Cerny206.Wide
