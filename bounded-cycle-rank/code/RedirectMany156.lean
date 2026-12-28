/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectDensity156

/-!
# Macroscopic simultaneous price descent forces a dense initial cross relation
-/

@[expose] public section

noncomputable section

namespace Cerny156.Crossing

open Finset

open Cerny104 Cerny155.Redirect

variable {Q E A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {w : List A} {q g d U l t : ℕ} {X : Finset E} {D : Finset (E × E)} {x y : E → Q}

omit [Fintype Q] [DecidableEq Q] in
private theorem through (inj : Set.InjOn (fun e ↦ run δ w (x e)) ↑X)
    {i : ℕ} {e r : E} (m : e ∈ X) (n : r ∈ X)
    (eq : run δ (w.take i) (x e) = run δ (w.take i) (x r)) : e = r := by
  apply inj m n
  change run δ w (x e) = run δ w (x r)
  have z := congrArg (run δ (w.drop i)) eq
  change (run δ (w.drop i) ∘ run δ (w.take i)) (x e) =
    (run δ (w.drop i) ∘ run δ (w.take i)) (x r) at z
  rwa [← run_cat,List.take_append_drop] at z

/-- Price descent along one word gives many cross edges at the initial
states. Distinct labels may share states between the two sides, but each
side is injective when the word ends. The relation D may overestimate
the initial affordable pairs. The estimate has no connectivity hypothesis. -/
theorem dense_descent (hd : 0 < d) (many : Fintype.card Q ≤ q*d)
    (before : ∀ e ∈ X, Apart δ t (x e) (y e))
    (after : ∀ e ∈ X, ¬ Apart δ l (run δ w (x e)) (run δ w (y e)))
    (left : Set.InjOn (fun e ↦ run δ w (x e)) ↑X)
    (right : Set.InjOn (fun e ↦ run δ w (y e)) ↑X)
    (cross : ∀ e ∈ X, ∀ r ∈ X, ¬ Apart δ U (x e) (y r) → (e,r) ∈ D)
    (limit : t+w.length ≤ U)
    (cost : Fintype.card Q*q + g + l ≤ t)
    (bill : (w.length+1)*q ≤ X.card*g) :
    gain d * (Fintype.card Q : ℝ)^2 ≤ D.card := by
  let C := fun x y ↦ ¬ Apart δ t x y
  let f := fun (e : E) (i : ℕ) ↦ (run δ (w.take i) (x e),run δ (w.take i) (y e))
  let I := range (w.length+1)
  have p : Injects X I f :=
    ⟨fun e m r n i _ h ↦ through (i:=i) left m n h,
     fun e m r n i _ h ↦ through (i:=i) right m n h⟩
  have hit : ∀ e ∈ X, ∀ k ∈ Ico l t, ∃ i ∈ I, C (f e i).1 (f e i).2 ∧ price δ (f e i) = k := by
    intro e m k s
    obtain ⟨a,b⟩ := mem_Ico.mp s
    obtain ⟨i,h,z,v⟩ := hits ((before _ m).down b.le)
      (fun r ↦ after _ m (r.down a))
    exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le h),fun r ↦ z (r.down b.le),v⟩
  have lim : Fintype.card Q*q+g ≤ (Ico l t).card := by rw [Nat.card_Ico]; omega
  obtain ⟨T,h,s,_⟩ := labeled p hit ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ lim
    (by unfold I; rwa [card_range]) univ
  rw [card_univ] at s
  refine h.dense p ?_ hd many s
  intro e m r n i _ z
  exact cross _ m _ n (fun a ↦ z (travel (w:=w.take i) a (by rw [List.length_take]; omega)))

#print axioms dense_descent

end Cerny156.Crossing
