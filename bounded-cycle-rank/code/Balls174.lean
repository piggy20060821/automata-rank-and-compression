/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Walk174

/-!
# Extracting two independent sets from a ball
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset
open scoped Classical
universe u
variable {V : Type u} {R : V → V → Prop} {x y z : V} {a b i j h n m d : ℕ} {P S T U : Finset V}

def Reversible (R : V → V → Prop) : Prop :=
  ∀ ⦃x y : V⦄, R x y → R y x

theorem Walk.append (p : Walk R i x y) (q : Walk R j y z) :
    Walk R (i+j) x z := by
  induction i generalizing x with
  | zero =>
    rw [Walk] at p
    simpa [p] using q
  | succ i ih =>
    rw [Walk] at p
    obtain ⟨t, hxt, hty⟩ := p
    rw [Nat.succ_add, Walk]
    exact ⟨t, hxt, ih hty⟩

theorem Walk.back (s : Reversible R) (p : Walk R i x y) : Walk R i y x := by
  induction i generalizing x with
  | zero =>
    rw [Walk] at p ⊢
    exact p.symm
  | succ i ih =>
    rw [Walk] at p
    obtain ⟨t, hxt, hty⟩ := p
    exact (ih hty).append (j := 1) (by rw [Walk]; exact ⟨x, s hxt, by rw [Walk]⟩)

theorem Walk.parity (s : Reversible R) (g : Girth R h)
    (hi : i ≤ h) (hj : j ≤ h) (p : Walk R i x y) (q : Walk R j x z) (e : R y z) :
    i%2 ≠ j%2 := by
  intro eq
  have w : Walk R (i+(j+1)) x x := p.append (by rw [Walk]; exact ⟨z,e,q.back s⟩)
  exact g (by omega : i+(j+1) ≤ 2*h+1) (by omega) w

def ball (R : V → V → Prop) (P : Finset V) (x : V) (i : ℕ) : Finset V :=
  P.filter fun y => ∃ j ≤ i, Walk R j x y

def Quiet (R : V → V → Prop) (P : Finset V) : Prop :=
  ∀ ⦃x⦄, x ∈ P → ∀ ⦃y⦄, y ∈ P → ¬ R x y

theorem ball_sub : ball R P x i ⊆ P := filter_subset _ _

theorem in_ball (hx : x ∈ P) : x ∈ ball R P x i :=
  mem_filter.mpr ⟨hx,0,Nat.zero_le _,by rw [Walk]⟩

theorem ball_step (hy : y ∈ ball R P x i) (hz : z ∈ P) (e : R y z) :
    z ∈ ball R P x (i+1) := by
  obtain ⟨_,j,hj,p⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hz,j+1,Nat.succ_le_succ hj,p.append
    (by rw [Walk]; exact ⟨z,e,by rw [Walk]⟩ : Walk R 1 y z)⟩

theorem two_sides (s : Reversible R) (g : Girth R h) (hi : i ≤ h) (P : Finset V) (x : V) :
    ∃ S T : Finset V, S ⊆ ball R P x i ∧ T ⊆ ball R P x i ∧ Disjoint S T ∧
    Quiet R S ∧ Quiet R T ∧ S ∪ T = ball R P x i := by
  let B := ball R P x i
  let even (y : V) := ∃ j ≤ i, Walk R j x y ∧ j%2 = 0
  refine ⟨B.filter even, B.filter (fun y => ¬ even y), filter_subset _ _, filter_subset _ _,
    disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro y hy hy'
    exact (mem_filter.mp hy').2 (mem_filter.mp hy).2
  · intro y hy z hz e
    obtain ⟨j,hj,p,hp⟩ := (mem_filter.mp hy).2
    obtain ⟨l,hl,q,hq⟩ := (mem_filter.mp hz).2
    exact p.parity s g (hj.trans hi) (hl.trans hi) q e (hp.trans hq.symm)
  · intro y hy z hz e
    obtain ⟨hy,ny⟩ := mem_filter.mp hy
    obtain ⟨hz,nz⟩ := mem_filter.mp hz
    obtain ⟨j,hj,p⟩ := (mem_filter.mp hy).2
    obtain ⟨l,hl,q⟩ := (mem_filter.mp hz).2
    have nj : j%2 ≠ 0 := fun eq => ny ⟨j,hj,p,eq⟩
    have nl : l%2 ≠ 0 := fun eq => nz ⟨l,hl,q,eq⟩
    exact p.parity s g (hj.trans hi) (hl.trans hi) q e (by omega)
  · ext y
    change y ∈ B.filter even ∪ B.filter (fun y => ¬ even y) ↔ y ∈ B
    simp only [mem_union, mem_filter]
    by_cases h' : even y <;> simp [h']

end Cerny174
