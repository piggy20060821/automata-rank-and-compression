/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectPrices156
public import Redirect155

/-!
# A price-drop bound along a single common word for arbitrary finite maps
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open Cerny104 Cerny155.Redirect

variable {Q A : Type*} {δ : A → Q → Q} {x y : Q} {w : List A} {k t l U : ℕ}

/-- Used only on pairs admitting a merger. -/
def price (δ : A → Q → Q) (p : Q × Q) : ℕ :=
  sInf {i : ℕ | ¬ Apart δ i p.1 p.2}

private theorem exact_price (a : A) (start : Apart δ k x y)
    (stop : ¬ Apart δ k (δ a x) (δ a y)) : price δ (δ a x, δ a y) = k := by
  let B := {i : ℕ | ¬ Apart δ i (δ a x) (δ a y)}
  change sInf B = k
  have m : k ∈ B := stop
  refine le_antisymm (Nat.sInf_le m) ?_
  by_contra! lt
  have cut : ¬ Apart δ (sInf B) (δ a x) (δ a y) := Nat.sInf_mem ⟨k,m⟩
  exact cut ((start.down (by omega : sInf B + 1 ≤ k)).next a)

/-- A unit-length input can lower the first merger cost by at most one. -/
theorem hits (start : Apart δ k x y)
    (stop : ¬ Apart δ k (run δ w x) (run δ w y)) :
    ∃ i ≤ w.length, ¬ Apart δ k (run δ (w.take i) x) (run δ (w.take i) y) ∧
      price δ (run δ (w.take i) x, run δ (w.take i) y) = k := by
  induction w generalizing x y with
  | nil => exact (stop start).elim
  | cons a w ih =>
    by_cases h : Apart δ k (δ a x) (δ a y)
    · obtain ⟨i,b,j,r⟩ := ih h stop
      exact ⟨i+1,Nat.succ_le_succ b,j,r⟩
    · exact ⟨1,Nat.succ_le_succ (Nat.zero_le _),h,exact_price a start h⟩

theorem travel (start : Apart δ U x y) (b : t + w.length ≤ U) :
    Apart δ t (run δ w x) (run δ w y) := by
  intro v hv
  have s := start (w++v) (by rw [List.length_append]; omega)
  rw [run_cat] at s
  exact s

variable [DecidableEq Q] [Fintype Q] {q g d : ℕ} {X : Finset (Q × Q)}

/-- No synchronizability or connectivity is needed. A list of labels is
represented by ordered pairs. Each label has a common word which lowers
its merger price. The cross pairs must be expensive at the start. -/
theorem no_descent (hd : 0 < d) (big : cutoff d ≤ Fintype.card Q)
    (many : Fintype.card Q ≤ q*d)
    (before : ∀ p ∈ X, Apart δ t p.1 p.2)
    (after : ∀ p ∈ X, ¬ Apart δ l (run δ w p.1) (run δ w p.2))
    (cross : ∀ p ∈ X, ∀ r ∈ X, p ≠ r → Apart δ U p.1 r.2)
    (limit : t+w.length ≤ U)
    (cost : Fintype.card Q*q + g + l ≤ t)
    (bill : (w.length+1)*q ≤ X.card*g) : False := by
  let C := fun x y ↦ ¬ Apart δ t x y
  let f := fun (p : Q × Q) (i : ℕ) ↦ (run δ (w.take i) p.1,run δ (w.take i) p.2)
  refine no_array (C:=C) (g:=g) (X:=X) (Y:=range (w.length+1)) (H:=Ico l t) (f:=f)
    (price:=price δ) hd big many ?_ ?_ ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ ?_ ?_
  · intro p m k s
    obtain ⟨a,b⟩ := mem_Ico.mp s
    obtain ⟨i,h,z,e⟩ := hits ((before _ m).down b.le)
      (fun r ↦ after _ m (r.down a))
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le h),fun r ↦ z (r.down b.le),e⟩
  · intro p m r n i _ h
    by_contra ne
    exact h (travel (w:=w.take i) (cross _ m _ n ne) (by rw [List.length_take]; omega))
  · rw [Nat.card_Ico]
    omega
  · rwa [card_range]

#print axioms no_descent

end Cerny156.Crossing
