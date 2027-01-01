/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideStars206

/-!
# The predecessor of the omitted state cannot be another center
-/

@[expose] public section

namespace Cerny206.Wide

namespace Dial.Tail

variable {Q : Type*} {B : Dial Q} {T : B.Tail} {x y z w r : Q}

/-- Exactly the two indicated vertices can be incident to more than one edge. -/
structure Duo (T : B.Tail) (r : Q) : Prop where
  base : r = T.a ∨ r = T.c
  root : ¬ T.Leaf r
  two : ∀ x, ¬ T.Leaf x → x = r ∨ x = T.h

namespace Stars

variable [Fintype Q] (S : T.Stars)
include S

theorem penult (bad : ¬ T.Leaf (B.F T.h)) (r : T.K T.h x) :
    T.K (B.F T.h) (B.F x) := by
  have lo := S.swap.three S.size
  have e : B.F T.h = T.p (T.t-1) := by
    have g := T.step (show T.t-1 < T.t by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ T.t)] at g
  rw [e] at bad ⊢
  obtain ⟨y,z,ne,g,f,_⟩ := S.two bad
  have lift (w : Q) (m : T.K (T.p (T.t-1)) w) : ∃ v, B.F v = w ∧ T.K T.h v := by
    have t := S.lift (by omega : 2 ≤ T.t-1) (by omega) bad m
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ T.t)] at t
  obtain ⟨u,pu,hu⟩ := lift _ g
  obtain ⟨v,pv,hv⟩ := lift _ f
  have uv : u ≠ v := fun p ↦ ne (pu.symm.trans ((congrArg B.F p).trans pv))
  rcases (S.two S.top).cover hu hv uv r with rfl|rfl
  · rwa [pu]
  · rwa [pv]

theorem shift_forbidden (bad : ¬ T.Leaf (B.F T.h)) (big : ¬ T.Leaf T.c) :
    ¬ T.V T.b ∧ ¬ T.K T.d T.h := by
  constructor
  · rintro ⟨z,bz⟩
    have zh := S.swap.bNeighbor S.size bz
    rw [zh] at bz
    have a := S.penult bad bz.flip
    rw [S.swap.au] at a
    have ac := (S.across T.lastEdge).mpr big
    have l := ac a.flip T.lastEdge
    have tt := S.swap.three S.size
    have e := T.step (by omega : T.t-1 < T.t)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T.t)] at e
    exact T.unequal (by omega : T.t-1 ≤ T.t) (by omega : 1 < T.t-1) (l.symm.trans e)
  intro dh
  have c := S.penult bad dh.flip
  rw [T.fall_d S.size] at c
  exact big ((S.across c.flip).mpr bad)

theorem leaf_before : T.Leaf (B.F T.h) := by
  by_contra bad
  rcases S.pair with ⟨a,_⟩|⟨la,c⟩
  · obtain ⟨x,k,m⟩ := Leaf.other a T.c
    have e := (S.aboveA a k m.symm).2
    rw [e] at bad
    exact bad ((S.across k.flip).mpr a)
  obtain ⟨outside,nodh⟩ := S.shift_forbidden bad c
  have t := S.swap.three S.size
  have d := (S.swap.either S.size).resolve_left outside
  have ld := S.leafD c
  obtain ⟨z,dz⟩ := d
  have zh : z ≠ T.h := fun e ↦ nodh (e ▸ dz)
  obtain ⟨w,fw⟩ := S.swap.preimage zh
  have ew : T.K T.e w := by
    apply S.swap.liftK S.size
    · rw [T.step (show 2 < T.t from t),fw]
      exact dz
    intro m
    exact m.left.elim (T.unequal t (by decide : 0 < 3)).symm
      (T.unequal t (by decide : 2 < 3)).symm
  have ev : T.V T.e := ⟨_,ew⟩
  have ce : T.K T.c T.e := by
    rcases S.swap.one S.size with (p|p)|(p|p)
    · exact (T.unequal t (by decide : 1 < 3) (la T.lastEdge p)).elim
    · exact (outside (V.implies p.symm T.va ev).1).elim
    · exact p
    · exact (outside (V.implies p.symm T.vc ev).1).elim
  have eh : T.e ≠ T.h := fun e ↦ S.top (e ▸ (S.across ce.flip).mpr c)
  have t4 : 4 ≤ T.t := by
    by_contra! l
    exact eh (congrArg T.p (show 3 = T.t by omega))
  have vd : T.K T.v T.d := by
    apply S.swap.liftK S.size
    · rw [T.step (show 3 < T.t from t4),T.fall_d S.size]
      exact ce.flip
    exact fun m ↦ m.left.elim (T.unequal t4 (by decide : 0 < 4)).symm
      (T.unequal t4 (by decide : 2 < 4)).symm
  have v := (S.across vd.flip).mp ld
  obtain ⟨u,lu,uh⟩ := S.swap.tip S.size
  have ch := T.unequal le_rfl (by omega : 1 < T.t)
  have uc : ¬ T.K u T.c := fun m ↦ ch (lu m uh)
  rcases S.swap.all u with rfl|⟨i,hi,rfl⟩
  · exact uc T.lastEdge
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl|rfl|rfl|rfl|lo
  · exact outside ⟨_,uh⟩
  · exact c lu
  · exact nodh uh
  · exact uc ce.flip
  exact S.run (by decide) lo hi v lu

theorem only (big : ¬ T.Leaf x) : x = T.a ∨ x = T.c ∨ x = T.h := by
  rcases S.swap.all x with e|⟨i,hi,rfl⟩
  · exact .inl e
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|lo
  · exact (big (S.swap.leaf_b S.size)).elim
  · exact .inr (.inl rfl)
  rcases hi.eq_or_lt with top|lt
  · exact .inr (.inr (congrArg T.p top))
  have pen := S.leaf_before
  have f := T.step (show T.t-1 < T.t by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ T.t)] at f
  exact (S.run lo (by omega : i ≤ T.t-1) (by omega) big (f ▸ pen)).elim

theorem duo : T.Duo T.a ∨ T.Duo T.c := by
  rcases S.pair with ⟨a,c⟩|⟨a,c⟩
  · refine .inl ⟨.inl rfl,a,?_⟩
    intro x cx
    rcases S.only cx with e|e|e
    · exact .inl e
    · exact (cx (e.symm ▸ c)).elim
    exact .inr e
  refine .inr ⟨.inr rfl,c,?_⟩
  intro x cx
  rcases S.only cx with e|e|e
  · exact (cx (e.symm ▸ a)).elim
  · exact .inl e
  exact .inr e

end Stars
end Dial.Tail

#print axioms Dial.Tail.Stars.duo

end Cerny206.Wide
