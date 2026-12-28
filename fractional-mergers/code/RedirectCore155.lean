/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectSlots155

/-!
# Common saturated vertices and strict expansion

Scores have numerator p and denominator q. All inequalities are cross-multiplied.
The neighbourhood operation is a union, including old vertices that have neighbours
inside the argument. No tie-breaking among maximizers is required.
-/

@[expose] public section

namespace Cerny155.Redirect

open Finset

variable {Q : Type*} [DecidableEq Q] {G : Q → Finset Q}
    {U X Y Z : Finset Q} {p q T : ℕ}

/-- Maximality of the neighbourhood score among all subsets of a fixed domain. -/
structure Best (G : Q → Finset Q) (U : Finset Q) (p q : ℕ) (X : Finset Q) : Prop where
  sub : X ⊆ U
  wins : ∀ Y ⊆ U, p * Y.card + q * (X.biUnion G).card ≤ p * X.card + q * (Y.biUnion G).card

theorem best_exists (G : Q → Finset Q) (U : Finset Q) (p q : ℕ) :
    ∃ X, Best G U p q X := by
  let f (Y : Finset Q) := p * Y.card + (q * (U.biUnion G).card - q * (Y.biUnion G).card)
  obtain ⟨X,hX,b⟩ := exists_max_image U.powerset f (powerset_nonempty _)
  have h := mem_powerset.mp hX
  refine ⟨X,h,?_⟩
  intro Y k
  have m := b Y (mem_powerset.mpr k)
  have a := Nat.mul_le_mul_left q (card_le_card (biUnion_subset_biUnion_of_subset_left G h))
  have c := Nat.mul_le_mul_left q (card_le_card (biUnion_subset_biUnion_of_subset_left G k))
  unfold f at m
  omega

/-- Every deleted subset of neighbours must be paid for by its endpoints in the maximizer. -/
theorem Best.cover (b : Best G U p q X) (k : Y ⊆ X.biUnion G)
    (e : Z ⊆ X) (all : ∀ x ∈ X, ∀ y ∈ Y, y ∈ G x → x ∈ Z) :
    q * Y.card ≤ p * Z.card := by
  have t := b.wins (X \ Z) (sdiff_subset.trans b.sub)
  have r : (X \ Z).biUnion G ⊆ X.biUnion G \ Y := by
    intro y hy
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp hy
    obtain ⟨i,j⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,i,m⟩,fun a ↦ j (all _ i _ a m)⟩
  have v := Nat.mul_le_mul_left q (card_le_card r)
  have a := congrArg (fun z ↦ p*z) (card_sdiff_add_card_eq_card e)
  have d := congrArg (fun z ↦ q*z) (card_sdiff_add_card_eq_card k)
  simp only [Nat.mul_add] at a d
  omega

/-- The available endpoints of a vertex in a designated set. -/
def slotsOf (G : Q → Finset Q) (X : Finset Q) (d : Q) := X.filter (fun s ↦ d ∈ G s)

theorem Best.strict (b : Best G U p q X) (lt : p < q) (Y : Finset Q)
    (k : Y ⊆ X.biUnion G) (n : Y.Nonempty) : Y.card < (Y.biUnion (slotsOf G X)).card := by
  have h : Y.biUnion (slotsOf G X) ⊆ X := by
    intro x m
    obtain ⟨y,_,z⟩ := mem_biUnion.mp m
    exact (mem_filter.mp z).1
  have t := b.cover k h (fun x a y c e ↦ mem_biUnion.mpr ⟨y,c,mem_filter.mpr ⟨a,e⟩⟩)
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right lt (card_pos.mpr n)).trans_le t)

/-- Intersecting with a maximizer can be paid for by the lost neighbours. -/
theorem Best.inter (b : Best G U p q X) (h : Y ⊆ U) :
    p * Y.card + q * ((Y ∩ X).biUnion G).card ≤
      p * (Y ∩ X).card + q * (Y.biUnion G).card := by
  have t := b.wins (Y ∪ X) (union_subset h b.sub)
  rw [union_biUnion] at t
  have i : (Y ∩ X).biUnion G ⊆ Y.biUnion G ∩ X.biUnion G :=
    subset_inter (biUnion_subset_biUnion_of_subset_left G inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left G inter_subset_right)
  have m := Nat.mul_le_mul_left q (card_le_card i)
  have a := congrArg (fun z ↦ p*z) (card_union_add_card_inter Y X)
  have d := congrArg (fun z ↦ q*z) (card_union_add_card_inter (Y.biUnion G) (X.biUnion G))
  simp only [Nat.mul_add] at a d
  omega

/-- An arbitrary selection of maximizers has a common part at all earlier horizons.
The lower bound on its size charges each original neighbour at most once. -/
theorem common {Γ : ℕ → Q → Finset Q} {F : ℕ → Finset Q}
    (inc : ∀ t x, Γ t x ⊆ Γ (t+1) x) (best : ∀ t ≤ T, Best (Γ t) U p q (F t))
    (sub : Y ⊆ U) :
    ∃ K ⊆ Y, (∀ t ≤ T, K ⊆ F t) ∧ p * Y.card ≤ p * K.card + q * (Y.biUnion (Γ T)).card := by
  induction T generalizing Y with
  | zero =>
    have b := best 0 le_rfl
    refine ⟨Y ∩ F 0,inter_subset_left,?_,?_⟩
    · intro t ht
      rw [Nat.eq_zero_of_le_zero ht]
      exact inter_subset_right
    have r := b.inter sub
    omega
  | succ T ih =>
    have g := best (T+1) le_rfl
    obtain ⟨K,k,r,i⟩ := ih (fun t ht ↦ best t (by omega))
      (show Y ∩ F (T+1) ⊆ U from inter_subset_left.trans sub)
    refine ⟨K,k.trans inter_subset_left,?_,?_⟩
    · intro t ht
      by_cases h : t ≤ T
      · exact r _ h
      rw [show t = T+1 by omega]
      exact k.trans inter_subset_right
    have a := g.inter sub
    have h : (Y ∩ F (T+1)).biUnion (Γ T) ⊆ (Y ∩ F (T+1)).biUnion (Γ (T+1)) :=
      biUnion_mono (fun x _ ↦ inc T x)
    have d := Nat.mul_le_mul_left q (card_le_card h)
    omega

#print axioms best_exists
#print axioms Best.strict
#print axioms common

end Cerny155.Redirect
