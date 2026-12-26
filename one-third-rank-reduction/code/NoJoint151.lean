/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Last151

/-!
# A physical kernel rectangle has no cheap joint merger
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


variable {z₀ : Q}

theorem Setup.no_fold (s : Setup δ S v z₀ N T D) (lim : Fintype.card Q ^ 5 ≤ h^3)
    (nl : Fintype.card Q + h + (D+v.length) ≤ T)
    (k : Folds δ S a x p y q) : ¬ MeetBy δ (D+v.length) x p := by
  rintro ⟨u,c,e⟩
  have f := (k.rect.act u).same s.sep e
  have all (i j : Q) (ne : i ≠ j) (m : δ a i = δ a j) : run δ u i = run δ u x := by
    rcases k.all s.win ne m with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    · rfl
    · exact f.1.symm
    · exact e.symm
    exact f.2.symm
  obtain ⟨w,b,t,r,i,j,a₁⟩ := s.win.tail
    (s.low.trans ((Nat.le_add_right ..).trans s.priced)) k.four.xy k.one
  have l := s.priced
  have d := s.low
  apply s.tail_block a₁ (by omega) lim nl
  · refine ⟨u,c,?_⟩
    rcases a₁.folds with g|g
    · exact (all _ _ g.four.xy g.one).trans (all _ _ g.four.pz g.two).symm
    exact (all _ _ g.four.xy g.one).trans (all _ _ g.four.pz.symm g.two.symm).symm
  refine ⟨u,c,?_⟩
  rcases a₁.folds with g|g
  · exact (all _ _ g.four.xy g.one).trans (all _ _ g.four.pz.symm g.two.symm).symm
  exact (all _ _ g.four.xy g.one).trans (all _ _ g.four.pz g.two).symm

def Locked (δ : A → Q → Q) (S : Finset Q) (L : ℕ) :=
  ∀ ⦃a : A⦄ ⦃x p y q⦄, Folds δ S a x p y q → ¬MeetBy δ L x p

/-- If all four inputs of two paired folds are in the current image, the
remaining suffix can merge at most one of the two displayed pairs into a
given fibre. This statement is used for an arbitrary real test. -/
theorem constant_step (safe : Locked δ S (D+v.length))
    (k : Folds δ S a x p y q) (m : f ∈ zone δ S)
    (w : List A) (c : 1+w.length ≤ D+v.length)
    (supp : ∀ i ∈ out δ u, f i ≠ 0 → run δ w (δ a i) = z₀)
    (t : x ∈ out δ u) (r : y ∈ out δ u) (b : p ∈ out δ u) (l : q ∈ out δ u) :
    f x = f y := by
  by_contra e
  have eq : run δ w (δ a x) = z₀ := by
    by_cases zero : f x = 0
    · rw [k.one]
      exact supp _ r (fun j ↦ e (zero.trans j.symm))
    exact supp _ t zero
  have eq' : run δ w (δ a p) = z₀ := by
    by_cases zero : f p = 0
    · rw [k.two]
      apply supp _ l
      intro j
      have y₀ := k.rect _ m
      rw [zero,j,add_zero,add_zero] at y₀
      exact e y₀
    exact supp _ b zero
  exact safe k ⟨a::w,by rw [List.length_cons];omega,eq.trans eq'.symm⟩

#print axioms Setup.no_fold

end Cerny151
