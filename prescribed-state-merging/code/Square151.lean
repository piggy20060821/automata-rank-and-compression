/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Fork151

/-!
# A four-point equality through every nonisolated label
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {X Y S F C E P R U V : Finset Q} {x y z p q i j r t : Q}
    {H : Finset Q → Prop} {G : ℕ → Finset Q → Prop} {n m d : ℕ}


structure Four (x p y z : Q) : Prop where
  xp : x ≠ p
  xy : x ≠ y
  xz : x ≠ z
  py : p ≠ y
  pz : p ≠ z
  yz : y ≠ z

theorem Four.first (a : Four x p y z) : Four p x y z :=
  ⟨a.xp.symm,a.py,a.pz,a.xy,a.xz,a.yz⟩
theorem Four.last (a : Four x p y z) : Four x p z y :=
  ⟨a.xp,a.xz,a.xy,a.pz,a.py,a.yz.symm⟩
theorem Four.swap (a : Four x p y z) : Four y z x p :=
  ⟨a.yz,a.xy.symm,a.py.symm,a.xz.symm,a.pz.symm,a.xp⟩

structure Panel (H : Finset Q → Prop) (x p y z : Q) : Prop where
  distinct : Four x p y z
  apart : ∀ ⦃C⦄, H C → x ∈ C → p ∉ C
  other : ∀ ⦃C⦄, H C → y ∈ C → z ∉ C
  cross : ∀ ⦃C⦄, H C → (x ∈ C ∨ p ∈ C ↔ y ∈ C ∨ z ∈ C)

theorem Fork.complete (a : Fork H U x y z) (b : Fork H V y x p)
    (c : Fork H V z x p) (f : Process H G 2) (h : G (n+1) V)
    (r : G (m+1) U) : Panel H x p y z := by
  have active := b.second.swap.blocks f h b.xz b.here
  obtain ⟨D,E,k⟩ := f.peel h b.right active
  have ys : y ∈ D := by
    by_contra t
    exact k.before (b.second.follow f k.ready k.upper t).2
  have zs : z ∈ D := by
    by_contra t
    exact k.before (c.second.follow f k.ready k.upper t).2
  have ye := b.second.swap.missing f k.after (k.sub.trans k.upper) b.xz k.stop
  have ze := c.second.swap.missing f k.after (k.sub.trans k.upper) c.xz k.stop
  have d := k.fork f ys ye zs ze a.yz
  refine ⟨⟨b.yz,a.xy,a.xz,b.xz.symm,c.xz.symm,a.yz⟩,
    fun _ ↦ b.distant f h,fun _ ↦ a.distant f r,?_⟩
  intro C l
  exact ⟨fun t ↦ t.elim (a.one l) (d.one l),fun t ↦ t.elim (b.one l) (c.one l)⟩

theorem Process.panel (f : Process H G 2) (h : G 3 R)
    (m : x ∈ R) (active : ¬Alone H R x) :
    ∃ p ∈ R, ∃ y ∈ R, ∃ z ∈ R, Panel H x p y z := by
  obtain ⟨U,y,z,r,l,a⟩ := f.fork (n:=2) h m active
  obtain ⟨D,E,b⟩ := f.peel (n:=1) r a.left
    (a.first.swap.blocks f r a.xy a.here)
  have xd : x ∈ D := by
    by_contra e
    exact b.before (a.first.follow f b.ready b.upper e).2
  have xe := a.first.swap.missing f b.after (b.sub.trans b.upper) a.xy b.stop
  obtain ⟨ze,z₀⟩ := a.second.follow f b.after (b.sub.trans b.upper) xe
  obtain ⟨p,i,s,t⟩ := b.lost_fork f xd xe
  have start : ¬Alone H D z := (a.second.down b.upper).swap.blocks f b.ready a.xz xd
  have b' : Cut H G 2 1 U z D E :=
    ⟨b.ready,b.after,b.upper,b.sub,b.loss,ze,start,z₀⟩
  have v := b'.fork f xd xe i s t.yz
  exact ⟨p,l (b.upper i),y,l a.left,z,l a.right,a.complete t v f b.ready r⟩

theorem Panel.balance [DecidableEq Q] (a : Panel H x p y z) (c : H C) :
    ones C x + ones C p = ones C y + ones C z := by
  have e := a.cross c
  have r := a.apart c
  have s := a.other c
  unfold ones
  split_ifs <;> first | norm_num1; done | tauto

#print axioms Process.panel

end Cerny151
