/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Forcing156

/-!
# A bound on repeated transfers in any finite transformation action
-/

@[expose] public section

noncomputable section

namespace Cerny156

namespace Growth

open Finset Cerny104 Cerny155.Redirect Cerny156.Redirect
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S V C R P D E X Y Z : Finset Q} {L T h t l j i k b : ℕ} {u v w : List A} {x y : Q}

/-- Start and end at the same root, with a single real word.
Removing any initial labels cannot erase more than that many outputs. -/
theorem Forcing.band (f : Forcing δ L T k) (p : Transfer δ L T v R P)
    {U m gap : ℕ} (len : v.length ≤ b) (hi : L+10*b ≤ U) (up : U+b ≤ T)
    (space : m*gap ≤ 3*b) (count : Fintype.card Q < m*(j/2+1))
    (fuel : j*k ≤ b) :
    ∃ l t X, ∃ w : List A, X ⊆ P.image (run δ v) ∧ Free δ t X ∧
      w.length ≤ 2*b ∧ t+w.length ≤ U ∧ gap+l ≤ t ∧
      ∀ Y ⊆ X, Free δ l (Y.image (run δ w)) → Y.card + j/2 ≤ X.card := by
  obtain ⟨l,t,X,ll,eq,tu,a,s,cap⟩ := choose_band δ (P.image (run δ v)) (L+5*b) gap count
  have sep (x) (m : x ∈ R) (y) (d : y ∈ X) : Apart δ t x y := by
    obtain ⟨z,g,rfl⟩ := mem_image.mp (a d)
    exact (p.apart _ m _ g).down (by omega)
  have both : (R ∪ X).card = R.card + X.card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ m d ↦ (sep _ m _ d).ne rfl)
  have together : Free δ t (R ∪ X) := by
    intro x m y d n
    rcases mem_union.mp m with h|i <;> rcases mem_union.mp d with q|r
    · exact (p.free _ h _ q n).down (by omega)
    · exact sep _ h _ r
    · exact (sep _ q _ i).symm
    exact s _ i _ r n
  obtain ⟨u,D,E,c,d,e⟩ := f.repeat (j:=j) together (by omega) (by omega)
  have cost : (u++v).length ≤ 2*b := by rw [List.length_append];omega
  have r : Free δ (L+v.length) (liftSet δ u D E (R ∪ X)) :=
    c.move together (by omega) (by omega)
  have gain := e.trans (p.grow _ r)
  have wide : (R ∪ X).card + j ≤
      (liftSet δ (u++v) (liftSet δ v R P D) (domain δ u E P) (R ∪ X)).card := by
    rw [repr]
    exact gain
  refine ⟨l,t,X,u++v,a,s,cost,by omega,by omega,?_⟩
  intro Y m free
  let F := liftSet δ v R P D
  let G := domain δ u E P
  let w := u++v
  have shift := c.chain p (by omega)
  have ins : Free δ l ((R ∪ Y).image (run δ w)) := by
    rw [image_union]
    have le : l+w.length ≤ T-v.length := by unfold w;omega
    intro x i y g n
    rcases mem_union.mp i with z|z <;> rcases mem_union.mp g with b|b
    · exact free_image p.free (by omega : l+w.length ≤ T-v.length) _ z _ b n
    · obtain ⟨x,h,rfl⟩ := mem_image.mp z
      obtain ⟨y,k,rfl⟩ := mem_image.mp b
      obtain ⟨y',k',rfl⟩ := mem_image.mp (a (m k))
      exact shifted (p.apart _ h _ k') (by omega)
    · obtain ⟨x,h,rfl⟩ := mem_image.mp z
      obtain ⟨y,k,rfl⟩ := mem_image.mp b
      obtain ⟨x',h',rfl⟩ := mem_image.mp (a (m h))
      exact shifted (p.apart _ k _ h').symm (by omega)
    exact free _ z _ b n
  have good := shift.residual ins (by omega)
  have fit : liftSet δ w F G (R ∪ Y) ⊆ R ∪ P.image (run δ v) := by
    unfold F G w
    rw [repr]
    exact union_subset_union (Subset.refl _) (image_mono _ inter_subset_right)
  have stop := combine_bound R fit good cap
  have sub : R ∪ Y ⊆ R ∪ X := union_subset_union (Subset.refl _) m
  have del := lift_bound sub δ w F G
  change (R ∪ X).card + j ≤ (liftSet δ w F G (R ∪ X)).card at wide
  have all : (R ∪ Y).card = R.card+Y.card := card_union_of_disjoint
    (disjoint_left.mpr fun _ h d ↦ (sep _ h _ (m d)).ne rfl)
  omega

#print axioms Forcing.band

end Growth

end Cerny156
