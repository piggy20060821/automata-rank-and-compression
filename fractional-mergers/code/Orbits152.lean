/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bill152

/-!
# Counting active periods on one real image
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny149 Cerny151 Function

open scoped Classical
universe uQ
variable {Q : Type uQ} {p : Q → Q} {x y : Q} {I : Finset (Finset Q)}
    {C R X Y Z P : Finset Q} {D U V : Finset ℕ} {m t s j i k n l L h W K : ℕ}

theorem card_bool {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ a ∈ S, if p a then 1 else 0 := by rw [← sum_filter];simp

theorem swap_count {α β : Type*} {X : Finset α} {Y : Finset β}
    (T : α → β → Prop) [∀ x, DecidablePred (T x)] [∀ y, DecidablePred (fun x ↦ T x y)] :
    ∑ x ∈ X, (Y.filter (T x)).card = ∑ y ∈ Y, (X.filter (fun x ↦ T x y)).card := by
  rw [sum_congr rfl (fun x (_ : x ∈ X) ↦ card_bool Y (T x)),sum_comm]
  apply sum_congr rfl
  intro y _
  rw [card_bool]

theorem period_iter (z : x ∈ periodicPts p) (j : ℕ) :
    minimalPeriod p (p^[j] x) = minimalPeriod p x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',minimalPeriod_apply (periodic_step z j),ih]

theorem period_mass [Fintype Q] (p : Q → Q) (l : ℕ) (u : ∃ x, minimalPeriod p x = l) :
    l ≤ (univ.filter (fun x ↦ minimalPeriod p x = l)).card := by
  obtain ⟨x,rfl⟩ := u
  by_cases s : 0 < minimalPeriod p x
  · have z := minimalPeriod_pos_iff_mem_periodicPts.mp s
    let f (j : ℕ) := p^[j] x
    rw [← card_range (minimalPeriod p x)]
    apply card_le_card_of_injOn f
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,by rw [card_range];exact period_iter z _⟩
    · intro i u j v e
      exact iterate_injOn_Iio_minimalPeriod (f:=p) (x:=x)
        (mem_range.mp u) (mem_range.mp v) e
  omega

theorem periods_sum [Fintype Q] (p : Q → Q) (X : Finset Q) :
    ∑ j ∈ X.image (minimalPeriod p), j ≤ Fintype.card Q := by
  refine (sum_le_sum (g:=fun l ↦ (univ.filter (fun x ↦ minimalPeriod p x = l)).card) ?_).trans ?_
  · intro l w
    obtain ⟨x,_,e⟩ := mem_image.mp w
    exact period_mass p l ⟨x,e⟩
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_le_univ _

theorem visits (per : 0 < l) (len : l ≤ n)
    {T : Q → Prop} (r : IsPeriodicPt p l x) (hit : T (p^[j] x)) :
    n ≤ l * ((range (2*n)).filter (fun i ↦ T (p^[i] x))).card := by
  let a := j%l
  have small : a < l := Nat.mod_lt j per
  have h : n/l+1 ≤ ((range (2*n)).filter (fun i ↦ T (p^[i] x))).card := by
    rw [← card_range (n/l+1)]
    apply card_le_card_of_injOn (fun t ↦ a+l*t)
    · intro t w
      have s := Nat.mul_le_mul_left l (Nat.le_of_lt_succ (mem_range.mp w))
      have b := Nat.mul_div_le n l
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),?_⟩
      rw [← r.iterate_mod_apply (a+l*t),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      unfold a
      rwa [r.iterate_mod_apply j]
    · intro i _ k _ e
      exact Nat.eq_of_mul_eq_mul_left per (Nat.add_left_cancel e)
  exact (Nat.lt_mul_div_succ n per).le.trans (Nat.mul_le_mul_left l h)

#print axioms visits
#print axioms periods_sum

end Cerny152
