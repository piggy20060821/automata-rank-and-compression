/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectSpan155

/-!
# A strict drop above half of the two-unit capacity

An optimum with a double entry gives a matched subsystem. At every other optimum
each of its matched pairs must still have total two. In the absence of any double
entry the all-one row is forced. Either alternative supplies a common linear test.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {r w : Q → ℕ} {H T M : ℕ} {S D X : Finset Q} {f : Q → Q}

private theorem positive_part (s : Safe δ H r) (m : Fintype.card Q ≤ total r)
    (n : (Heavy r).Nonempty) :
    ∃ X ⊆ Heavy r, X.Nonempty ∧ Best (near δ H) (Heavy r) 1 1 X := by
  obtain ⟨X,b⟩ := best_exists (near δ H) (Heavy r) 1 1
  rcases eq_empty_or_nonempty X with rfl | e
  · refine ⟨Heavy r,Subset.refl _,n,Subset.refl _,?_⟩
    intro Y h
    have t := b.wins Y h
    simp at t
    have r' := s.surplus
    simp only [one_mul]
    omega
  exact ⟨X,b.sub,e,b⟩

private theorem unit_match (b : Best (near δ H) S 1 1 X) :
    ∃ f, Matching (X.biUnion (near δ H)) (slotsOf (near δ H) X) f := by
  apply select
  intro Y h
  have j : Y.biUnion (slotsOf (near δ H) X) ⊆ X := by
    intro x g
    obtain ⟨y,_,t⟩ := mem_biUnion.mp g
    exact (mem_filter.mp t).1
  have p := b.cover h j (fun x hx y hy m ↦
    mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,m⟩⟩)
  simpa using p

private theorem exact_cost
    (b : Matching D (slotsOf (near δ H) X) f) (s : Safe δ H r)
    (cap : total (paint X D r) ≤ total r) (i : Disjoint X D) :
    (∑ y ∈ D, r y) = loss X r ∧ ∀ y ∈ D, r y + r (f y) = 2 := by
  have inside : D.image f ⊆ X := by
    intro x h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (b.fits y m)).1
  have a := sum_le_sum_of_subset (f:=fun x ↦ 2-r x) inside
  rw [sum_image (fun x hx y hy e ↦ b.unique x hx y hy e)] at a
  have e (y : Q) (m : y ∈ D) : r y ≤ 2 - r (f y) := by
    have k := s.pair (x:=f y) (y:=y) (mem_filter.mp (b.fits y m)).2
    omega
  have v := sum_le_sum e
  have t := balance i s
  unfold loss at t
  have eq : (∑ y ∈ D, r y) = ∑ y ∈ D, (2-r (f y)) := by omega
  refine ⟨by unfold loss; omega,?_⟩
  intro y m
  have o := (sum_eq_sum_iff_of_le e).mp eq y m
  have g := s.cap (f y)
  omega

/-- A common one- or two-point test at a fixed mass upper bound. -/
theorem reading (size : 3 ≤ Fintype.card Q) (large : Fintype.card Q ≤ M)
    (cap : ∀ w, Safe δ H w → total w ≤ M) :
    ∃ C : Finset Q, C.card ≤ 2 ∧ ∃ k : ℕ, 0 < k ∧
      ∀ w, Safe δ H w → total w = M → ∑ x ∈ C, w x = k := by
  by_cases h : ∃ r, Safe δ H r ∧ total r = M ∧ (Heavy r).Nonempty
  · obtain ⟨r,a,t,n⟩ := h
    obtain ⟨X,g,e,b⟩ := positive_part a (by omega) n
    let D := X.biUnion (near δ H)
    have i : Disjoint X D := by
      apply disjoint_left.mpr
      intro x m d
      obtain ⟨y,z,j⟩ := mem_biUnion.mp d
      have u := a.pair j
      rw [heavy_mem.mp (g m),heavy_mem.mp (g z)] at u
      omega
    obtain ⟨f,u⟩ := unit_match b
    have paid (w : Q → ℕ) (s : Safe δ H w) (k : total w = M) :
        (∑ y ∈ D, w y) = loss X w ∧ ∀ y ∈ D, w y + w (f y) = 2 :=
      exact_cost u s ((cap _ (s.paint i)).trans k.ge) i
    rcases eq_empty_or_nonempty D with l | ⟨y,j⟩
    · obtain ⟨x,m⟩ := e
      refine ⟨{x},by simp,2,by decide,?_⟩
      intro w s k
      have z := (paid w s k).1
      rw [l,sum_empty] at z
      have o := (sum_eq_zero_iff_of_nonneg
        (f:=fun x ↦ 2-w x) (fun _ _ ↦ Nat.zero_le _)).mp z.symm x m
      have q := s.cap x
      rw [sum_singleton]
      omega
    have ne : y ≠ f y := by
      intro l
      exact disjoint_left.mp i (mem_filter.mp (u.fits y j)).1 (l ▸ j)
    refine ⟨{y,f y},(card_pair ne).le,2,by decide,?_⟩
    intro w s k
    rw [sum_pair ne]
    exact (paid w s k).2 y j
  have pos : 0 < (univ : Finset Q).card := by rw [card_univ];omega
  obtain ⟨x,m⟩ := card_pos.mp pos
  refine ⟨{x},by simp,1,by decide,?_⟩
  intro w s k
  have e (y : Q) (_ : y ∈ univ) : w y ≤ 1 := by
    have t := s.cap y
    by_contra! l
    exact h ⟨w,s,k,y,heavy_mem.mpr (by omega)⟩
  have l : ∑ y, w y = ∑ _y : Q, (1 : ℕ) := by
    apply le_antisymm (sum_le_sum e)
    simpa [total] using (large.trans k.ge)
  rw [sum_singleton]
  exact (sum_eq_sum_iff_of_le e).mp l x m

/-- Staying feasible for another n-1 steps forces a strictly larger earlier row. -/
theorem drop (sc : Cerny110.TransitiveAction δ)
    (reset : ∃ w : List A, ∀ x y, run δ w x = run δ w y)
    (size : 3 ≤ Fintype.card Q)
    (s : Safe δ (H + (Fintype.card Q - 1)) r) (large : Fintype.card Q ≤ total r) :
    ∃ w, Safe δ H w ∧ total r < total w := by
  by_contra! h
  obtain ⟨C,t,k,p,e⟩ := reading size large h
  apply impossible (r:=r) sc reset (C:=C) (by omega) p (by omega)
  intro v b
  exact e _ (s.shift (by omega)) (total_send δ v r)

#print axioms reading
#print axioms drop

end Cerny155.Redirect
