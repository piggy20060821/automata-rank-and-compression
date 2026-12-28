/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Traces151

/-!
# Two lost labels control every test through the isolated point
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {X Y S F C E P R U V : Finset Q} {x y z p q i j r t : Q}
    {H : Finset Q → Prop} {G : ℕ → Finset Q → Prop} {n m d : ℕ}


structure Fork (H : Finset Q → Prop) (U : Finset Q) (x y z : Q) : Prop where
  here : x ∈ U
  left : y ∈ U
  right : z ∈ U
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  first : Edge H U x y
  second : Edge H U x z
  one : ∀ ⦃C⦄, H C → x ∈ C → y ∈ C ∨ z ∈ C
  both : ∀ ⦃C⦄, H C → x ∈ C → y ∈ C → z ∉ C

theorem Fork.flip (a : Fork H U x y z) : Fork H U x z y :=
  ⟨a.here,a.right,a.left,a.xz,a.xy,a.yz.symm,a.second,a.first,
    fun _ c b ↦ (a.one c b).symm,fun _ c b m l ↦ a.both c b l m⟩

theorem Cut.neighbor (a : Cut H G 2 n R x U V) (f : Process H G 2)
    (m : y ∈ U) (l : y ∉ V) :
    ∃ z ∈ U, z ∉ V ∧ z ≠ y ∧ Edge H U x z := by
  have e : x ≠ y := fun e ↦ l (e ▸ a.stays)
  obtain ⟨C,c,h,ny⟩ := f.sep e
  obtain ⟨z,r,b,g⟩ := a.meets f c h
  have diff : z ≠ y := fun e ↦ ny (e ▸ g)
  refine ⟨z,r,b,diff,C,c,h,g,?_⟩
  intro t mt j
  by_cases k : t ∈ V
  · exact Or.inl (a.stop.unique f a.after c h j k)
  exact Or.inr ((two_lost a.sub a.loss r b m l diff mt k).resolve_right
    (fun e ↦ ny (e ▸ j)))

theorem Cut.fork (a : Cut H G 2 n R x U V) (f : Process H G 2)
    (m : y ∈ U) (l : y ∉ V) (r : z ∈ U) (b : z ∉ V) (diff : y ≠ z) :
    Fork H U x y z := by
  have edge (i j : Q) (im : i ∈ U) (il : i ∉ V)
      (jm : j ∈ U) (jl : j ∉ V) (e : i ≠ j) : Edge H U x i := by
    obtain ⟨k,s,t,w,edge⟩ := a.neighbor f jm jl
    rwa [(two_lost a.sub a.loss im il jm jl e s t).resolve_right w] at edge
  have c := edge y z m l r b diff
  have e : x ≠ y := fun e ↦ l (e ▸ a.stays)
  have g : x ≠ z := fun e ↦ b (e ▸ a.stays)
  refine ⟨a.sub a.stays,m,r,e,g,diff,c,edge z y r b m l diff.symm,?_,?_⟩
  · intro C k h
    obtain ⟨i,t,w,u⟩ := a.meets f k h
    rcases two_lost a.sub a.loss m l r b diff t w with rfl|rfl
    · exact Or.inl u
    · exact Or.inr u
  · intro C k h i j
    obtain ⟨D,d,u,v,q⟩ := c
    have sub : ∀ p ∈ U, p ∈ D → p ∈ C := by
      intro p mp l
      rcases q p mp l with rfl|rfl
      · exact h
      · exact i
    exact (q _ r (f.antichain a.ready d k sub _ r j)).elim g.symm diff.symm

theorem Cut.lost_fork (a : Cut H G 2 n R x U V) (f : Process H G 2)
    (m : y ∈ U) (l : y ∉ V) : ∃ z ∈ U, z ∉ V ∧ Fork H U x y z := by
  obtain ⟨z,r,b,d,_⟩ := a.neighbor f m l
  exact ⟨z,r,b,a.fork f m l r b d.symm⟩

theorem Process.fork (f : Process H G 2) (ready : G (n+1) R)
    (m : x ∈ R) (active : ¬Alone H R x) :
    ∃ U y z, G n U ∧ U ⊆ R ∧ Fork H U x y z := by
  obtain ⟨U,V,c⟩ := f.peel ready m active
  have ex : ∃ y ∈ U, y ∉ V := by
    by_contra! s
    exact c.before (c.stop.down fun a ↦ s a)
  obtain ⟨y,b,r⟩ := ex
  obtain ⟨z,_,_,t⟩ := c.lost_fork f b r
  exact ⟨U,y,z,c.ready,c.upper,t⟩

theorem Fork.distant (a : Fork H U x y z) (f : Process H G 2) (h : G (n+1) U)
    (c : H C) (m : y ∈ C) : z ∉ C := by
  have active := a.first.swap.blocks f h a.xy a.here
  obtain ⟨R,V,b⟩ := f.peel h a.left active
  have l := b.sub.trans b.upper
  have nx := a.first.swap.missing f b.after l a.xy b.stop
  have hz := (a.second.follow f b.after l nx).1
  intro k
  exact a.yz (b.stop.unique f b.after c m k hz).symm

#print axioms Process.fork

end Cerny151
