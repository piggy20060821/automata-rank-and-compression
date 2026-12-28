/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Orbits152

/-!
# Few periods on which a nonsparse cyclic contribution is possible
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

def lit (I : Finset (Finset Q)) (x : Q) : Prop := ∃ C ∈ I, x ∈ C

def live (p : Q → Q) (I : Finset (Finset Q)) (R : Finset Q) :=
  R.filter (fun x ↦ x ∈ periodicPts p ∧ ∃ t : ℕ, lit I (p^[t] x))

theorem live_mem : x ∈ live p I R ↔ x ∈ R ∧ x ∈ periodicPts p ∧
    ∃ t : ℕ, lit I (p^[t] x) := mem_filter

def cost (p : Q → Q) (I : Finset (Finset Q)) (n : ℕ) (x : Q) :=
  ((range (2*n)).filter (fun j ↦ lit I (p^[j] x))).card

def lane (p : Q → Q) (X : Finset Q) (i : ℕ) :=
  X.filter (fun x ↦ minimalPeriod p x = i)

def busy (p : Q → Q) (X : Finset Q) (L : ℕ) :=
  (X.image (minimalPeriod p)).filter (fun i ↦ i ≤ (lane p X i).card * L)

def skip (p : Q → Q) (X : Finset Q) (L : ℕ) :=
  X.filter (fun x ↦ minimalPeriod p x ∉ busy p X L)

theorem busy_mem : i ∈ busy p X L ↔ i ∈ X.image (minimalPeriod p) ∧
    i ≤ (lane p X i).card * L := mem_filter

theorem skip_size [Fintype Q] (p : Q → Q) (X : Finset Q) (L : ℕ) :
    (skip p X L).card * L ≤ Fintype.card Q := by
  let T := X.image (minimalPeriod p) \ busy p X L
  have e : skip p X L = X.filter (fun x ↦ minimalPeriod p x ∈ T) := by
    ext x
    simp only [skip,mem_filter,T,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1,mem_image_of_mem _ h.1,h.2⟩,fun h ↦ ⟨h.1,h.2.2⟩⟩
  rw [e,← sum_card_fiberwise_eq_card_filter,sum_mul]
  refine (sum_le_sum (g:=id) ?_).trans ?_
  · intro i u
    obtain ⟨k,l⟩ := mem_sdiff.mp u
    exact (lt_of_not_ge (fun s ↦ l (busy_mem.mpr ⟨k,s⟩))).le
  exact (sum_le_sum_of_subset sdiff_subset).trans (periods_sum p X)

theorem lanes_cost [Fintype Q] (nn : Fintype.card Q ≤ n)
    (h : i ∈ busy p (live p I R) L) :
    n ≤ (∑ x ∈ lane p (live p I R) i, cost p I n x)*L := by
  obtain ⟨m,y⟩ := busy_mem.mp h
  obtain ⟨x,w,rfl⟩ := mem_image.mp m
  obtain ⟨_,r,_⟩ := live_mem.mp w
  have pos := minimalPeriod_pos_of_mem_periodicPts r
  have u : minimalPeriod p x ≤ n :=
    (period_mass p _ ⟨x,rfl⟩).trans ((card_le_univ _).trans nn)
  let Z := lane p (live p I R) (minimalPeriod p x)
  have f : Z.card*n ≤ minimalPeriod p x * (∑ z ∈ Z, cost p I n z) := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    obtain ⟨_,_,t,c⟩ := live_mem.mp m
    exact visits pos u (e ▸ isPeriodicPt_minimalPeriod p z) c
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ Z.card*L*n := Nat.mul_le_mul_right _ y
    _ = Z.card*n*L := Nat.mul_right_comm ..
    _ ≤ (minimalPeriod p x * (∑ z ∈ Z, cost p I n z))*L := Nat.mul_le_mul_right _ f
    _ = _ := Nat.mul_assoc ..

#print axioms lanes_cost

end Cerny152
