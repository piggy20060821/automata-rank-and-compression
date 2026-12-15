/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Doubling104

/-!
# Every nonzero product of word differences satisfying the minimum tests has exponential cost in states
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Layers
open Finset Design Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K] {δ : A → Q → Q}
  {r : ℕ} {a b v : List A}

/-- Products are written in operator order, so the head acts last on vectors. -/
def chain (δ : A → Q → Q) (K : Type*) [Field K] : List (List A × List A) → Op Q K
  | [] => LinearMap.id
  | (u,w)::l => (action K (run δ u) - action K (run δ w)).comp (chain δ K l)

theorem push_suffix (m : Minimum δ r) (s : Simple δ)
    (l : List (List A × List A)) (z : V Q K)
    (pairs : ∀ p ∈ l, Parallel δ r p.1 p.2) {v : List A}
    (nz : action K (run δ v) (chain δ K l z) ≠ 0) :
    2^(l.length + 1)*(r-1) + 2 ≤ rk δ v + r := by
  induction l generalizing v with
  | nil =>
    have hi : 1 < rk δ v := by
      by_contra! low
      exact nz (action_low low _)
    have h := m.minimal v hi
    simp only [List.length_nil,zero_add,pow_one]
    omega
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have h : Parallel δ r a b := pairs _ List.mem_cons_self
    have tail : ∀ p ∈ l, Parallel δ r p.1 p.2 := fun p hp ↦ pairs p (List.mem_cons_of_mem _ hp)
    have diff : action K (run δ (a++v)) (chain δ K l z) ≠
                action K (run δ (b++v)) (chain δ K l z) := by
      rw [run_cat,run_cat,action_comp,action_comp]
      rw [chain,LinearMap.comp_apply,LinearMap.sub_apply,map_sub] at nz
      exact sub_ne_zero.mp nz
    have ne : run δ (a++v) ≠ run δ (b++v) := by intro e; rw [e] at diff; exact diff rfl
    have g := m.growth s h ne
    have step : 2^(l.length+1)*(r-1) + 2 ≤ rk δ (a++v) + r := by
      by_cases p : action K (run δ (a++v)) (chain δ K l z) = 0
      · rw [m.equal_rank s (m.prop h v)]
        exact ih tail (fun q ↦ diff (p.trans q.symm))
      exact ih tail p
    rw [List.length_cons,pow_succ' 2 (l.length+1),mul_assoc]
    omega

theorem depth (m : Minimum δ r) (s : Simple δ)
    (l : List (List A × List A)) (pairs : ∀ p ∈ l, Parallel δ r p.1 p.2)
    (nz : chain δ K l ≠ 0) :
    1+(2^(l.length+1)-1)*(r-1) ≤ Fintype.card Q := by
  have nz' : ∃ z : V Q K, chain δ K l z ≠ 0 := by
    by_contra! g
    exact nz (LinearMap.ext g)
  obtain ⟨z,hz⟩ := nz'
  have eq : action K (run δ []) (chain δ K l z) = chain δ K l z := by
    apply Subtype.ext
    funext x
    rw [action_apply,Finset.sum_eq_single x]
    · simp
    · intro y _ ne; simp [ne]
    simp
  have result := push_suffix m s l z pairs (v := []) (by rw [eq];exact hz)
  have c : rk δ [] = Fintype.card Q := by simp [rk,show run δ [] = id from rfl]
  rw [c] at result
  obtain ⟨v,hv⟩ := m.occurs
  have bound : r ≤ Fintype.card Q := hv ▸ (show rk δ v ≤ Fintype.card Q from
    card_image_le.trans (le_of_eq card_univ))
  have lo := m.lower
  rw [Nat.sub_mul,one_mul]
  omega

#print axioms depth
end Layers

end Cerny104
