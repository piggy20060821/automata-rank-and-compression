/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Split110

/-!
# An omission has a decisive adjacent transposition near the front
-/

@[expose] public section

noncomputable section

namespace Cerny187

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

namespace Exchange

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n : ℕ}

def Lands (δ : A → Q → Q) (v : List A) (y : Q) (w : List A) :=
  y ∈ out δ (w++v)

/-- The hypothesis says that an observer does not see any adjacent exchange in
the first part of a computation. There is no bound on the later continuation. -/
def SymmetricThrough (δ : A → Q → Q) (v : List A) (y : Q) (n : ℕ) :=
  ∀ (p : List A), p.length ≤ n → ∀ (a b : A) (t : List A),
    Lands δ v y (p ++ a :: b :: t) → Lands δ v y (p ++ b :: a :: t)

theorem permitted (h : SymmetricThrough δ v y n) (eq : u.Perm w)
    (p t : List A) (len : p.length + u.length ≤ n) :
    Lands δ v y (p ++ u ++ t) → Lands δ v y (p ++ w ++ t) := by
  induction eq generalizing p with
  | nil => exact id
  | cons a _ ih =>
    have b := ih (p++[a]) (by simp only [List.length_append,List.length_cons,List.length_nil] at len ⊢; omega)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using b
  | swap a b l =>
    simpa only [List.append_assoc,List.cons_append] using h p (by omega) b a (l++t)
  | trans f _ g j =>
    exact fun x ↦ j p (by rw [← f.length_eq]; exact len) (g p len x)

theorem first_part (h : SymmetricThrough δ v y n) (eq : u.Perm w)
    (t : List A) (len : u.length ≤ n) :
    Lands δ v y (u ++ t) → Lands δ v y (w ++ t) := by
  simpa using permitted h eq [] t (by simpa using len)

theorem front (h : SymmetricThrough δ v y (2*Fintype.card Q))
    (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (len : p.length ≤ Fintype.card Q) : Lands δ v y p := by
  obtain ⟨x,_,endx⟩ := mem_go.mp vis
  obtain ⟨t,small,link⟩ := short_path (sc (run δ p x) x)
  have hit : Lands δ v y (p++t) := by
    apply mem_go.mpr
    refine ⟨x,mem_univ _,?_⟩
    simp only [run_cat,Function.comp_apply,link,endx]
  have ok := first_part h (List.perm_append_comm (l₁:=p) (l₂:=t)) []
    (by rw [List.length_append];omega)
  have m : Lands δ v y (t++p) := by simpa using ok (by simpa using hit)
  unfold Lands at *
  rw [List.append_assoc,out_append] at m
  exact go_mono δ (subset_univ _) _ m

/-- Drop the next letter if prepending it has no effect on the whole image.
Otherwise keep it at the front and charge the strict decrease. -/
theorem all_lengths (h : SymmetricThrough δ v y (2*Fintype.card Q))
    (sc : TransitiveAction δ) (vis : y ∈ out δ v) (t p : List A)
    (small : p.length + (out δ p).card ≤ Fintype.card Q) :
    Lands δ v y (p++t) := by
  induction t generalizing p with
  | nil => simpa using front h sc vis (p:=p) (by omega)
  | cons a t ih =>
    have non : 0 < Fintype.card Q :=
      Fintype.card_pos_iff.mpr ⟨y⟩
    have turn := first_part h
      (List.perm_middle (a:=a) (l₁:=p) (l₂:=[])).symm t
      (by simp only [List.length_cons,List.length_append,List.length_nil]; omega)
    suffices ok : Lands δ v y ((a::p)++t) by simpa using turn (by simpa using ok)
    have sub : out δ (a::p) ⊆ out δ p := by
      change out δ ([a]++p) ⊆ _
      rw [out_append]
      exact go_mono δ (subset_univ _) _
    by_cases eq : out δ (a::p) = out δ p
    · have k := ih p small
      unfold Lands at k ⊢
      rw [List.append_assoc,out_append,eq]
      rwa [List.append_assoc,out_append] at k
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
    exact ih _ (by rw [List.length_cons]; omega)

theorem decisive (sc : TransitiveAction δ) (vis : y ∈ out δ v)
    (gone : y ∉ out δ (z++v)) :
    ∃ (r : List A) (a b : A) (t : List A), r.length ≤ 2*Fintype.card Q ∧
      y ∈ out δ ((r ++ a :: b :: t) ++ v) ∧ y ∉ out δ ((r ++ b :: a :: t) ++ v) := by
  by_contra! no
  have h : SymmetricThrough δ v y (2*Fintype.card Q) := by
    intro p small a b t hit
    exact no p a b t small hit
  have ok := all_lengths h sc vis z [] (by simp [card_le_univ])
  exact gone (by simpa [Lands] using ok)

#print axioms decisive

end Exchange

end Cerny187
