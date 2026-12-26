/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwoChoices157

/-!
# Three mandatory representatives in every short image
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}
open Cerny114
variable {π : ℕ → ℕ}

omit [Fintype Q] in
private theorem as_pair (nz : F.Nonempty) (few : F.card ≤ 2) :
    ∃ a b : Q, F = {a,b} := by
  rcases eq_or_lt_of_le few with e|e
  · obtain ⟨a,b,_,g⟩ := card_eq_two.mp e
    exact ⟨a,b,g⟩
  obtain ⟨a,g⟩ := card_eq_one.mp (by have := card_pos.mpr nz; omega : F.card = 1)
  exact ⟨a,a,by simp [g]⟩

/-- A resistant actual image forces multiplicity in every cheaply collapsible
mandatory set. This does not assume any density of mandatory pairs. -/
theorem Scale.three (b : Scale (Fintype.card Q) s t J ρ U P)
    (sc : TransitiveAction δ) (size : Fintype.card Q ≤ s*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/s))
    (more : (out δ u).card < (out δ w).card)
    (need : Required δ F (Fintype.card Q^2/s + Fintype.card Q^2/boost s s))
    (col : collapse δ p F x) (cost : p.length ≤ P)
    (short : q.length ≤ 2*Fintype.card Q) :
    3 ≤ (F ∩ out δ q).card := by
  let h := Fintype.card Q^2/s
  let L := Fintype.card Q^2/boost s s
  have budget := b.hit
  have total := b.total
  have win : Window δ (fun I ↦ Required δ I J) h L := by
    refine ⟨fun _ a p l ↦ a p (by unfold h L at *; omega),?_⟩
    intro S m
    have a := Cerny152.max_scaled sc b.ps size hard m b.big
    rwa [← sq] at a
  have pin : Held δ h p x := by
    intro v l
    obtain ⟨y,m⟩ := need v (l.trans (Nat.le_add_right ..))
    exact in_range.mpr ⟨y,by simpa only [run_cat,Function.comp_apply] using col _ m⟩
  by_contra! few
  obtain ⟨y,m⟩ := need q (by omega)
  obtain ⟨a,d,two⟩ := as_pair
    (show (F ∩ out δ q).Nonempty from ⟨_,mem_inter.mpr ⟨m,in_range.mpr ⟨_,rfl⟩⟩⟩)
    (by omega)
  have keep := b.table.direct sc win pin cost (by unfold h;omega) need two
    (fun _ e _ f ↦ (col _ e).trans (col _ f).symm) cost short
  have rr : Essential δ (pull δ (q++p) x) := by
    intro v
    obtain ⟨z,hz,iz⟩ := not_disjoint_iff.mp (keep v)
    obtain ⟨r,rfl⟩ := in_range.mp iz
    refine ⟨r,in_pull.mpr ?_⟩
    simpa only [run_cat,Function.comp_apply] using col _ hz
  obtain ⟨z,hz⟩ := rr []
  obtain ⟨v,c,j⟩ := rr.rank sc ⟨_,hz⟩ (fun _ i ↦ in_pull.mp i)
    w ((out δ w).card-1) ⟨u,by omega⟩
  rw [show (out δ w).card-((out δ w).card-1) = 1 by omega,one_mul,List.length_append] at c
  rw [out_append,hard_iff.mp hard v (by omega)] at j
  omega

#print axioms Scale.three

end Cerny157
