/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SparsePath157

/-!
# Endpoint witnesses may be chosen pair by pair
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

theorem thin [Nonempty Q] (hd : 0 < d) (many : Fintype.card Q ≤ e*d)
    (src : Block.Apart δ h L T (v ++ w) Y)
    (clear : ∀ x, ¬ Mutual δ h L l x x)
    (room : v.length + t ≤ T) (cost : Fintype.card Q*e + g + l ≤ t)
    (bill : (w.length+1)*e ≤ r*g)
    (low : ∀ u : List A, u.length ≤ w.length →
      (edges (Mutual δ h L t) (out δ (v ++ u))).card ≤ K)
    (small : (K : ℝ) < gain d * (Fintype.card Q : ℝ)^2) :
    ∃ Z : Finset Q, SafeSet δ h L l Z ∧ Y.card ≤ Z.card + 2*r := by
  have cover : Covered (Mutual δ h L l) ∅ Y r := by
    by_contra bad
    obtain ⟨P,sh,sz⟩ := find_sheet bad
    have lifts (j : Q × Q) (m : j ∈ P) :
        ∃ x y, run δ (v ++ w) x = j.1 ∧ run δ (v ++ w) y = j.2 ∧
          ¬ Mutual δ h L T x y := by
      obtain ⟨a,b,c,_⟩ := sh.edge _ m
      exact src _ a _ b (fun eq ↦ clear _ (eq ▸ c))
    choose! x y info using lifts
    let f := fun j ↦ run δ v (x j)
    let g' := fun j ↦ run δ v (y j)
    have p (j) (m : j ∈ P) :
        run δ w (f j) = j.1 ∧ run δ w (g' j) = j.2 := by
      obtain ⟨a,b,_⟩ := info _ m
      simpa only [f,g',run_cat,Function.comp_apply] using And.intro a b
    have left : Set.InjOn (fun j ↦ run δ w (f j)) ↑P := by
      intro i hi j hj eq
      exact sh.left hi hj ((p i hi).1.symm.trans (eq.trans (p j hj).1))
    have right : Set.InjOn (fun j ↦ run δ w (g' j)) ↑P := by
      intro i hi j hj eq
      exact sh.right hi hj ((p i hi).2.symm.trans (eq.trans (p j hj).2))
    refine small.not_ge (dense hd many ?_ ?_ left right ?_ cost (by rwa [sz]) low)
    · intro j m a
      exact (info _ m).2.2 ((Mutual.pull (u:=v) (x:=x j) (y:=y j) a).more room)
    · intro j m
      rw [(p _ m).1,(p _ m).2]
      exact (sh.edge _ m).2.2.1
    exact fun j _ ↦ ⟨in_range.mpr ⟨x j,rfl⟩,in_range.mpr ⟨y j,rfl⟩⟩
  obtain ⟨U,sub,sm,cut⟩ := cover
  refine ⟨Y \ U,?_,by have := card_sdiff_add_card_eq_card sub; omega⟩
  intro x ix y iy e
  obtain ⟨j,a⟩ := mem_sdiff.mp ix
  obtain ⟨k,b⟩ := mem_sdiff.mp iy
  exact (cut x j y k e (notMem_empty _)).elim a b

#print axioms thin

end Descent

end Cerny157
