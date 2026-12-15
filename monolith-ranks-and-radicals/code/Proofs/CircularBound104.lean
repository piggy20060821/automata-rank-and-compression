/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import CyclicBlocks104

/-!
# Circular lower bound from word actions, over any field
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset Augmentation

namespace Design

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]
  {δ : A → Q → Q} {r : ℕ} {E : Finset Q} {w : List A} {f : Q → Q}

theorem Linear.blockOrMany {D : Finset (Finset Q)} (l : Linear D r)
    (c : OrbitAll f) (a : ∀ i, shift f i E ∈ D) (ne : E.Nonempty)
    (nb : ¬ Block f E) : Fintype.card Q ≤ D.card := by
  obtain ⟨x,_⟩ := ne
  choose v hv using c x
  let h := fun y ↦ shift f (v y) E
  have inj : Function.Injective h := by
    intro y z eq
    by_contra neq
    have e : shift f (v y) E = shift f (v z) E := eq
    have diff (u : Q) : f^[v y] u ≠ f^[v z] u := by
      intro same
      obtain ⟨j,hj⟩ := c u x
      have b : f^[v y] x = f^[v z] x := by
        rw [← hj,← Function.iterate_add_apply,← Function.iterate_add_apply,
          Nat.add_comm (v y) j,Nat.add_comm (v z) j,
          Function.iterate_add_apply,Function.iterate_add_apply,same]
      rw [hv,hv] at b
      exact neq b
    have inc (i) {u : Q} (p : u ∈ shift f i E) :
        f^[v y] u ∈ shift f (v y+i) E ∧ f^[v z] u ∈ shift f (v y+i) E := by
      rw [shift_add]
      refine ⟨mem_image_of_mem _ p,?_⟩
      rw [shift_comm,e,shift_comm]
      exact mem_image_of_mem _ p
    apply nb
    intro i j q
    obtain ⟨u,hu⟩ := q
    obtain ⟨p,s⟩ := mem_inter.mp hu
    obtain ⟨i₁,i₂⟩ := inc _ p
    obtain ⟨j₁,j₂⟩ := inc _ s
    apply shift_inj c.injective (v y)
    rw [← shift_add,← shift_add]
    by_contra bad
    exact diff u (card_le_one.mp (l.thin _ (a _) _ (a _) bad) _
      (mem_inter.mpr ⟨i₁,j₁⟩) _ (mem_inter.mpr ⟨i₂,j₂⟩))
  have j : univ.image h ⊆ D := by
    intro B b
    obtain ⟨y,_,rfl⟩ := mem_image.mp b
    exact a (v y)
  have d := card_le_card j
  rwa [card_image_of_injective _ inj,card_univ] at d

omit [DecidableEq Q] [Fintype Q] in
theorem power_word (δ : A → Q → Q) (w : List A) (i : ℕ) :
    ∃ u, run δ u = (run δ w)^[i] := by
  induction i with
  | zero => exact ⟨[],rfl⟩
  | succ i ih =>
    obtain ⟨u,h⟩ := ih
    exact ⟨w ++ u,by rw [run_cat,h]; rfl⟩

omit [DecidableEq Q] in
theorem OrbitAll.units (c : OrbitAll (run δ w)) : TransitiveUnits δ := by
  intro x y
  obtain ⟨i,q⟩ := c x y
  obtain ⟨u,h⟩ := power_word δ w i
  exact ⟨u,h.symm ▸ c.injective.iterate i,by rw [h,q]⟩

theorem Former.cyclicOrbit (m : Former δ r) (irr : Irred K δ)
    (c : OrbitAll (run δ w)) : Fintype.card Q ≤ (images δ r).card := by
  by_contra! small
  have blk (F) (hf : F ∈ images δ r) : Block (run δ w) F := by
    by_contra n
    have a (i) : shift (run δ w) i F ∈ images δ r := by
      obtain ⟨u,h⟩ := power_word δ w i
      rw [shift,← h]
      exact m.permute hf (by rw [h]; exact c.injective.iterate i)
    have h := m.large
    have p := uniform hf
    exact small.not_ge ((m.linear irr).blockOrMany c a (card_pos.mp (by omega)) n)
  obtain ⟨E,a,F,b,n,x,h⟩ := m.overlap irr.simple
  obtain ⟨u,v⟩ := mem_inter.mp h
  have p := uniform a
  have s := m.large
  exact n (Block.unique c (blk E a) (blk F b) u v (p.trans (uniform b).symm) (by omega))

/-- The cycle can be an arbitrary word, and irreducibility is over any field. -/
theorem Former.circularBound (m : Former δ r) (irr : Irred K δ)
    (cycle : ∃ w, OrbitAll (run δ w)) : r*r ≤ Fintype.card Q + 1 := by
  obtain ⟨w,c⟩ := cycle
  exact m.thickOrbit irr c.units (m.cyclicOrbit irr c)

theorem Former.circularLetter (m : Former δ r) (irr : Irred K δ)
    (cycle : ∃ a, OrbitAll (δ a)) : r*r ≤ Fintype.card Q + 1 := by
  obtain ⟨a,h⟩ := cycle
  exact m.circularBound irr ⟨[a],h⟩

end Design

#print axioms Design.Former.circularBound
#print axioms Design.Former.circularLetter

end Cerny104
