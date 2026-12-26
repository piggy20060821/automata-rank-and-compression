/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Route151

/-!
# A combinatorial test system with controlled single-step deletions
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {X Y S F C E P R U V : Finset Q} {x y z p q i j r t : Q}
    {H : Finset Q → Prop} {G : ℕ → Finset Q → Prop} {n m d : ℕ}


/-- A displayed singleton trace. -/
def Alone (H : Finset Q → Prop) (R : Finset Q) (x : Q) :=
  ∃ C, H C ∧ x ∈ C ∧ ∀ y ∈ R, y ∈ C → y = x

/-- A displayed pair trace. The order in which points are named is immaterial. -/
def Edge (H : Finset Q → Prop) (R : Finset Q) (x y : Q) :=
  ∃ C, H C ∧ x ∈ C ∧ y ∈ C ∧ ∀ t ∈ R, t ∈ C → t = x ∨ t = y

/-- The budget counts available isolations, each of which can take many letters. -/
structure Cut (H : Finset Q → Prop) (G : ℕ → Finset Q → Prop)
    (d n : ℕ) (R : Finset Q) (x : Q) (U V : Finset Q) : Prop where
  ready : G n U
  after : G n V
  upper : U ⊆ R
  sub : V ⊆ U
  loss : U.card ≤ V.card + d
  stays : x ∈ V
  before : ¬ Alone H U x
  stop : Alone H V x

structure Process (H : Finset Q → Prop) (G : ℕ → Finset Q → Prop)
    (d : ℕ) : Prop where
  sep : ∀ ⦃x y⦄, x ≠ y → ∃ C, H C ∧ x ∈ C ∧ y ∉ C
  hits : ∀ ⦃n R⦄, G n R → ∀ ⦃C⦄, H C → ∃ x ∈ R, x ∈ C
  antichain : ∀ ⦃n R⦄, G n R → ∀ ⦃C E⦄, H C → H E →
    (∀ x ∈ R, x ∈ C → x ∈ E) → ∀ x ∈ R, x ∈ E → x ∈ C
  peel : ∀ ⦃n R⦄, G (n+1) R → ∀ ⦃x⦄, x ∈ R →
    ¬ Alone H R x → ∃ U V, Cut H G d n R x U V

theorem Alone.down (a : Alone H R x) (sub : U ⊆ R) : Alone H U x := by
  obtain ⟨C,h,c,e⟩ := a
  exact ⟨C,h,c,fun y m ↦ e y (sub m)⟩

theorem Edge.swap (a : Edge H R x y) : Edge H R y x := by
  obtain ⟨C,h,c,b,e⟩ := a
  exact ⟨C,h,b,c,fun z m l ↦ (e z m l).symm⟩

theorem Edge.down (a : Edge H R x y) (sub : U ⊆ R) : Edge H U x y := by
  obtain ⟨C,h,c,b,e⟩ := a
  exact ⟨C,h,c,b,fun z m ↦ e z (sub m)⟩

theorem Edge.follow (a : Edge H R x y) (f : Process H G d)
    (h : G n U) (s : U ⊆ R) (e : x ∉ U) : y ∈ U ∧ Alone H U y := by
  obtain ⟨C,c,p,q,r⟩ := a
  have t : ∀ z ∈ U, z ∈ C → z = y := by
    intro z m l
    exact (r z (s m) l).resolve_left (fun b ↦ e (b ▸ m))
  obtain ⟨z,m,l⟩ := f.hits h c
  exact ⟨(t z m l) ▸ m,C,c,q,t⟩

theorem Alone.fixed (a : Alone H R x) (f : Process H G d)
    (h : G n U) (s : U ⊆ R) : x ∈ U := by
  obtain ⟨C,c,_,r⟩ := a
  obtain ⟨z,m,l⟩ := f.hits h c
  exact (r z (s m) l) ▸ m

theorem Alone.unique (a : Alone H R x) (f : Process H G d)
    (h : G n R) (c : H C) (p : x ∈ C) (q : y ∈ C) (m : y ∈ R) : y = x := by
  obtain ⟨E,b,_,e⟩ := a
  exact e _ m (f.antichain h b c (fun t l r ↦ (e t l r).symm ▸ p) _ m q)

theorem Edge.blocks (a : Edge H R x y) (f : Process H G d)
    (h : G n R) (e : y ≠ x) (m : y ∈ R) : ¬Alone H R x := by
  obtain ⟨C,c,p,q,_⟩ := a
  intro t
  exact e (t.unique f h c p q m)

theorem Edge.missing (a : Edge H R x y) (f : Process H G d)
    (h : G n U) (s : U ⊆ R) (e : y ≠ x) (r : Alone H U x) : y ∉ U :=
  fun m ↦ (a.down s).blocks f h e m r

theorem Cut.meets (a : Cut H G d n R x U V) (f : Process H G d)
    (c : H C) (b : x ∈ C) : ∃ y ∈ U, y ∉ V ∧ y ∈ C := by
  by_contra! r
  refine a.before ⟨C,c,b,?_⟩
  intro y m h
  exact a.stop.unique f a.after c b h (by_contra fun e ↦ r y m e h)

theorem two_lost (s : V ⊆ U) (l : U.card ≤ V.card+2)
    (p : x ∈ U) (q : x ∉ V) (r : y ∈ U) (t : y ∉ V) (e : x ≠ y)
    (b : z ∈ U) (c : z ∉ V) : z = x ∨ z = y := by
  classical
  have a : U \ V = ({x,y} : Finset Q) := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,p,q,r,t]
    · rw [card_sdiff_of_subset s,card_insert_of_notMem (by simpa using e),card_singleton]
      omega
  have m := mem_sdiff.mpr (show z ∈ U ∧ z ∉ V from ⟨b,c⟩)
  simpa only [a,mem_insert,mem_singleton] using m

end Cerny151
