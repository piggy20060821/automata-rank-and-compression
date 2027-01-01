/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideCost206

/-!
# The exact converse and the physical pair reaching the threshold
-/

@[expose] public section

namespace Cerny206.Wide

open Cerny104 Cerny202.Pressure Finset

variable {Q A : Type*} {G : A → Q → Q} {δ : Bool → Q → Q} {s : Bool}

theorem physical_pair_bound [Fintype Q] {x y : Q} {l : ℕ} (g : ExactPair G x y l) :
    l ≤ (Fintype.card Q).choose 2 := by
  classical
  choose p q d using fun i : Fin l ↦ g.descend (t := i.val+1) i.isLt
  let f (i : Fin l) := ({p i,q i} : Finset Q)
  have bound : (univ : Finset (Fin l)).card ≤ ((univ : Finset Q).powersetCard 2).card := by
    apply card_le_card_of_injOn f
    · exact fun i _ ↦ mem_powersetCard.mpr
        ⟨subset_univ _, card_pair ((d i).ne (by omega))⟩
    intro i _ j _ e
    have eq := exact_unique (exact_match (d i)
      (match_pair e ((d i).ne (by omega)))) (d j)
    exact Fin.ext (by omega)
  simpa only [card_univ, Fintype.card_fin, card_powersetCard] using bound

namespace Polygon

theorem half_budget {t k r l : ℕ} (m : k ≡ (t+1)/2+r [MOD t+1])
    (left : (t+1)*k ≤ l) (right : (t+1)*r ≤ (t+1)/2+l) :
    (t+1).choose 2 ≤ l := by
  rw [Nat.choose_two_right,Nat.add_sub_cancel]
  by_cases big : (t+1)/2 ≤ k
  · have p := Nat.mul_le_mul_left (t+1) (show t ≤ k+k by omega)
    rw [Nat.mul_add] at p
    omega
  have extra : t+1 ≤ (t+1)/2+r := by
    by_contra! sm
    have e := m.eq_of_lt_of_lt (by omega) sm
    omega
  have b := Nat.mul_le_mul_left (t+1) (show t+1 ≤ r+r by omega)
  rw [Nat.mul_add (t+1) r r, Nat.mul_add (t+1) t 1, Nat.mul_one] at b
  omega

variable (P : Polygon δ s)

/-- The physical pair 0 and floor(n/2) really needs at least binom(n,2) keys. -/
theorem hard {w : List Bool}
    (g : run δ w (P.p 0) = run δ w (P.p ((P.t+1)/2))) :
    (P.t+1).choose 2 ≤ w.length := by
  obtain ⟨a,k,m,p,r,u,b⟩ := P.counter w (Nat.zero_le _)
  obtain ⟨c,l,o,q,t,v,d⟩ := P.counter w (show (P.t+1)/2 ≤ P.t by omega)
  have price := P.price g p q r t u v
  rw [Nat.zero_add] at price
  exact half_budget price (by omega) (by omega)

theorem pair [Fintype Q] : ExactPair δ (P.p 0) (P.p ((P.t+1)/2)) ((Fintype.card Q).choose 2) := by
  obtain ⟨k,g⟩ := exactPair_exists
    ((P.reset (P.p 0)).trans (P.reset (P.p ((P.t+1)/2))).symm)
  obtain ⟨w,e,q⟩ := g.1
  have le := P.hard q
  rw [← P.card,e] at le
  rwa [← le_antisymm (physical_pair_bound g) le]

end Polygon

/-- The complete classification as an equivalence, over the original two-letter alphabet. -/
theorem binary_iff [Fintype Q] (δ : Bool → Q → Q) (n : 5 ≤ Fintype.card Q) :
    (∃ x y, ExactPair δ x y ((Fintype.card Q).choose 2)) ↔
      ∃ s : Bool, CernyTable (δ s) (δ (!s)) := by
  constructor
  · rintro ⟨_,_,g⟩
    exact binary_classification n g
  rintro ⟨s,h⟩
  obtain ⟨P⟩ := h.polygon
  exact ⟨_,_,P.pair⟩

#print axioms physical_pair_bound
#print axioms Polygon.pair
#print axioms binary_iff

end Cerny206.Wide
