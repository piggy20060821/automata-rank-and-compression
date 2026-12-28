/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SmallCell175

/-!
# A short word of rank less than three times minimum
-/

@[expose] public section

noncomputable section

namespace Cerny175

open Finset Module Cerny104 Cerny105 Cerny105.Rows Cerny110
open scoped Classical
universe u
variable {Q : Type u} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P S T U V I J C D : Finset Q} {p q w v z : List A} {x y : Q}
    {i j k b d m n r t : ℕ} {F : Set (Finset Q)} {f g : Q → ℚ}

theorem thin_column (small : S.card < 3 * (out δ z).card) :
    ∃ y ∈ out δ z, (S.filter fun x => run δ z x = y).card ≤ 2 := by
  by_contra! large
  have l := sum_le_sum (s := out δ z) (f := fun _ => 3)
    (g := fun y => (S.filter fun x => run δ z x = y).card) large
  rw [sum_card_fiberwise_eq_card_filter,sum_const_nat (m := 3) (fun _ _ => rfl),mul_comm] at l
  exact small.not_ge (l.trans (card_le_card (filter_subset ..)))

/-- A common preparation of length b simply supplies a split; different words
for the individual pairs would be sufficient as well. -/
theorem pull_test (least : Least δ z) (small : (out δ v).card < 3 * (out δ z).card) :
    ∃ C : Finset Q, ExactOne (family δ z) C ∧ ∃ f : Q → ℚ, Reads δ C v.length f := by
  obtain ⟨y,hy,l⟩ := thin_column small
  let B := univ.filter (fun x => run δ z x = y)
  have base : ExactOne (family δ z) B :=
    least.once hy (fun x => by simp [B])
  let C := univ.filter (fun x => run δ z (run δ v x) = y)
  have tr : ExactOne (family δ z) C := by
    intro I hi
    obtain ⟨x,hx,xB,uniq⟩ := base (closed δ z hi v)
    obtain ⟨q,hq,ee⟩ := mem_go.mp hx
    have inj : Set.InjOn (run δ v) ↑I :=
      go_inj (by rw [least.size (closed δ z hi v),least.size hi])
    refine ⟨q,hq,?_,?_⟩
    · simp only [C,mem_filter,mem_univ,true_and,ee]
      exact (mem_filter.mp xB).2
    intro t ht ct
    refine inj ht hq (Eq.trans (uniq _ (run_mem ht _ _) ?_) ee.symm)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ct).2⟩
  obtain ⟨c,hc⟩ := pair_split δ l
  have pull : Split δ C v.length (fun x => c (run δ v x)) := by
    intro x hx u hu eq
    have k := hc (mem_filter.mpr ⟨run_mem (mem_univ x) δ v,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨run_mem (mem_univ u) δ v,(mem_filter.mp hu).2⟩) eq
    obtain ⟨w,len,e⟩ := k
    have em : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact ⟨v,le_rfl,e⟩
  obtain ⟨x,_,m,_⟩ := tr (origin δ z)
  exact ⟨C,tr,pull.reader ⟨x,m⟩⟩

theorem three_times (sc : TransitiveAction δ) (least : Least δ z)
    (small : (out δ v).card < 3 * (out δ z).card)
    (hk : k ≤ Fintype.card Q - (out δ z).card) :
    ∃ w : List A, k ≤ Fintype.card Q - (out δ w).card ∧
       w.length ≤ k^2 + k*(v.length-1) := by
  obtain ⟨_,e,_,h⟩ := pull_test least small
  exact pay sc e h hk

#print axioms three_times

end Cerny175
