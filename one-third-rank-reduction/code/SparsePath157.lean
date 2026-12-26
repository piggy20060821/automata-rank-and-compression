/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockBasis157
public import Clock156

/-!
# Simultaneous cuts for semantic conflict prices
-/

@[expose] public section

noncomputable section

namespace Cerny157

namespace Descent

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
variable {P : Finset (Q × Q)} {E : Type*} {D : Finset E} {f g' : E → Q} {b₀ e r₀ : ℕ}

private theorem hits (start : ¬ Mutual δ h L k x y)
    (stop : Mutual δ h L k (run δ w x) (run δ w y)) :
    ∃ i ≤ w.length, Mutual δ h L k (run δ (w.take i) x) (run δ (w.take i) y) ∧
      Cerny156.Reserve.price δ h L (run δ (w.take i) x) (run δ (w.take i) y) = k := by
  induction w generalizing x y with
  | nil => exact (start stop).elim
  | cons a w ih =>
    by_cases e : Mutual δ h L k (δ a x) (δ a y)
    · refine ⟨1,Nat.succ_le_succ (Nat.zero_le _),e,le_antisymm (price_le e) ?_⟩
      by_contra! small
      exact start ((Mutual.pull (u:=[a]) (x:=x) (y:=y) (h:=h) (L:=L)
        (t:=Cerny156.Reserve.price δ h L (δ a x) (δ a y)) price_hit).more
        (by change Cerny156.Reserve.price δ h L (δ a x) (δ a y) < k at small
            rw [List.length_singleton]; omega))
    obtain ⟨i,b,j,r⟩ := ih e stop
    exact ⟨i+1,Nat.succ_le_succ b,j,r⟩

omit [Fintype Q] [DecidableEq Q] in
private theorem through (inj : Set.InjOn (fun e ↦ run δ w (f e)) ↑D)
    {i : ℕ} {e r : E} (m : e ∈ D) (n : r ∈ D)
    (eq : run δ (w.take i) (f e) = run δ (w.take i) (f r)) : e = r := by
  apply inj m n
  change run δ w (f e) = run δ w (f r)
  have z := congrArg (run δ (w.drop i)) eq
  change (run δ (w.drop i) ∘ run δ (w.take i)) (f e) =
    (run δ (w.drop i) ∘ run δ (w.take i)) (f r) at z
  rwa [← run_cat,List.take_append_drop] at z

set_option maxHeartbeats 500000 in
/-- If many distinct pairs become affordable along a common path, one
of its actual intermediate images must have quadratically many conflicts. -/
theorem dense (hd : 0 < d) (many : Fintype.card Q ≤ e*d)
    (before : ∀ j ∈ D, ¬ Mutual δ h L t (f j) (g' j))
    (after : ∀ j ∈ D, Mutual δ h L l (run δ w (f j)) (run δ w (g' j)))
    (left : Set.InjOn (fun j ↦ run δ w (f j)) ↑D)
    (right : Set.InjOn (fun j ↦ run δ w (g' j)) ↑D)
    (orig : ∀ j ∈ D, f j ∈ out δ v ∧ g' j ∈ out δ v)
    (cost : Fintype.card Q*e + g + l ≤ t)
    (bill : (w.length+1)*e ≤ D.card*g)
    (low : ∀ u : List A, u.length ≤ w.length →
      (edges (Mutual δ h L t) (out δ (v ++ u))).card ≤ K) :
    gain d * (Fintype.card Q : ℝ)^2 ≤ K := by
  let C := Mutual δ h L t
  let F := fun (j : E) (i : ℕ) ↦ (run δ (w.take i) (f j), run δ (w.take i) (g' j))
  let I := range (w.length+1)
  let price₀ := fun z : Q × Q ↦ Cerny156.Reserve.price δ h L z.1 z.2
  have inj : Injects D I F :=
    ⟨fun _ m _ n i _ h ↦ through (i:=i) left m n h,
     fun _ m _ n i _ h ↦ through (i:=i) right m n h⟩
  have all (j) (m : j ∈ D) (k) (s : k ∈ Ico l t) :
      ∃ i ∈ I, C (F j i).1 (F j i).2 ∧ price₀ (F j i) = k := by
    obtain ⟨a,b⟩ := mem_Ico.mp s
    obtain ⟨i,h,z,p⟩ := hits (k:=k) (fun r ↦ before _ m (r.more b.le)) ((after _ m).more a)
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le h),z.more b.le,p⟩
  have lim : Fintype.card Q*e+g ≤ (Ico l t).card := by rw [Nat.card_Ico]; omega
  obtain ⟨tabs0,info,size,_⟩ := labeled inj all ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ lim
    (by unfold I; rwa [card_range]) univ
  rw [card_univ] at size
  let Good := fun Y ↦ ∃ u : List A, u.length ≤ w.length ∧ Y = out δ (v ++ u)
  have tabs : Pages C Good tabs0 := by
    refine ⟨info.explicit inj,info.cheap,?_⟩
    intro z
    obtain ⟨i,_,cut⟩ := info.cuts z
    refine ⟨out δ (v ++ w.take i),⟨w.take i,by rw [List.length_take]; omega,rfl⟩,?_⟩
    intro x y entry
    obtain ⟨j,hj,eq⟩ := cut entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨Cerny154.after (orig j hj).1 _,Cerny154.after (orig j hj).2 _⟩
  apply tabs.dense _ hd many size
  rintro _ ⟨u,hu,rfl⟩
  exact low _ hu

#print axioms dense

end Descent

end Cerny157
