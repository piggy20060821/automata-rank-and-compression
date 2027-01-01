/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideConverse206

/-!
# Positive labels on unordered pairs

This uses the positive-integer convention for the numbering in Section 3.3
of F. Gonze, Subset Properties and Synchronization of Finite State Automata,
UCLouvain, 2019. Diagonal pairs receive an auxiliary zero. The merger
assumption is essential for turning a lower bound into a finite distance.
-/

@[expose] public section

namespace Cerny206.Labels

open Cerny104 Cerny202.Pressure Cerny206.Wide Finset

variable {Q A : Type*} {δ : A → Q → Q}

/-- Each unordered pair has a unique positive label, and each letter
can decrease the label by at most one, including the last step. -/
structure Positive (δ : A → Q → Q) (d : Q → Q → ℕ) : Prop where
  diag : ∀ x, d x x = 0
  pos : ∀ x y, x ≠ y → 0 < d x y
  symm : ∀ x y, d x y = d y x
  sep : ∀ x y p q, x ≠ y → d x y = d p q → Match x y p q
  step : ∀ a x y, d x y ≤ d (δ a x) (δ a y) + 1

theorem Positive.cost {d : Q → Q → ℕ} (h : Positive δ d)
    (w : List A) (x y : Q) (e : run δ w x = run δ w y) : d x y ≤ w.length := by
  induction w generalizing x y with
  | nil =>
    change x = y at e
    simp [e,h.diag]
  | cons a w ih =>
    rw [List.length_cons]
    exact (h.step a x y).trans (Nat.succ_le_succ (ih _ _ e))

theorem Positive.large [Fintype Q] {d : Q → Q → ℕ} (h : Positive δ d)
    (n : 2 ≤ Fintype.card Q) :
    ∃ x y, (Fintype.card Q).choose 2 ≤ d x y := by
  classical
  let N := (Fintype.card Q).choose 2
  let P := (univ : Finset Q).powersetCard 2
  have rep (p : ↥P) : ∃ x y, x ≠ y ∧ p.val = ({x,y} : Finset Q) :=
    card_eq_two.mp (mem_powersetCard.mp p.property).2
  choose x y hx he using rep
  by_contra! low
  let f (p : ↥P) : Fin (N-1) :=
    ⟨d (x p) (y p) - 1, by
      have g := h.pos _ _ (hx p)
      have t : d (x p) (y p) < N := low _ _
      omega⟩
  have inj : Function.Injective f := by
    intro p q eq
    have z : d (x p) (y p) - 1 = d (x q) (y q) - 1 := congrArg Fin.val eq
    have p₀ := h.pos _ _ (hx p)
    have q₀ := h.pos _ _ (hx q)
    have u := h.sep (x p) (y p) (x q) (y q) (hx p) (by omega)
    apply Subtype.ext
    rw [he p,he q]
    rcases u with ⟨r,s⟩ | ⟨r,s⟩
    · rw [r,s]
    · rw [r,s,pair_comm]
  have bound := Fintype.card_le_of_injective f inj
  have impossible : N ≤ N-1 := by simpa [P,N] using bound
  have pos : 0 < N := Nat.choose_pos n
  omega

/-- The equivalence uses only eventual pair mergers, with any alphabet. -/
theorem equivalent [Fintype Q] (δ : A → Q → Q) (n : 2 ≤ Fintype.card Q)
    (merges : ∀ x y, ∃ w, run δ w x = run δ w y) :
    (∃ d, Positive δ d) ↔ ∃ x y, ExactPair δ x y ((Fintype.card Q).choose 2) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨x,y,large⟩ := h.large n
    obtain ⟨w,e⟩ := merges x y
    obtain ⟨k,g⟩ := exactPair_exists e
    obtain ⟨v,l,eq⟩ := g.1
    have le := h.cost v _ _ eq
    rw [l] at le
    exact ⟨x,y,by rwa [← le_antisymm (physical_pair_bound g) (large.trans le)]⟩
  · rintro ⟨x,y,g⟩
    obtain ⟨d,good,sep⟩ := numbered g
    refine ⟨d,?_,?_,?_,fun _ _ _ _ ↦ sep,?_⟩
    · exact fun i ↦ exact_unique (good i i) (exact_diagonal δ i)
    · intro i j ne
      obtain ⟨w,hw,e⟩ := (good i j).1
      cases w with
      | nil => exact (ne e).elim
      | cons a u => rw [← hw,List.length_cons]; omega
    · exact fun i j ↦ exact_unique (good i j) (exact_reverse (good j i))
    · intro a i j
      obtain ⟨v,hv,e⟩ := (good (δ a i) (δ a j)).1
      have b := (good i j).2 (a :: v) e
      rwa [List.length_cons,hv] at b

/-- The two-letter classification with the hypothesis expressed as labels. -/
theorem binary [Fintype Q] (δ : Bool → Q → Q) (n : 5 ≤ Fintype.card Q)
    (s : ∃ w, Resets δ w) :
    (∃ d, Positive δ d) ↔ ∃ i : Bool, CernyTable (δ i) (δ (!i)) := by
  obtain ⟨w,hw⟩ := s
  exact (equivalent δ (by omega) (fun x y ↦ ⟨w,hw x y⟩)).trans (binary_iff δ n)

#print axioms equivalent
#print axioms binary

end Cerny206.Labels
