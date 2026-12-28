/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Columns149

/-!
# An eventual compression creates overlapping distinct inverse columns
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}

def Separate (δ : A → Q → Q) (S : Finset Q) (n : ℕ) : Prop :=
  ∀ ⦃u w : List A⦄, u.length ≤ n → w.length ≤ n → ∀ ⦃x⦄,
    x ∈ inv δ S u → x ∈ inv δ S w → inv δ S u = inv δ S w

theorem cover (sc : TransitiveAction δ) (ne : S.Nonempty) (x : Q) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 1 ∧ x ∈ inv δ S u := by
  obtain ⟨y,m⟩ := ne
  obtain ⟨u,c,e⟩ := sc.short x y
  exact ⟨u,c,mem_inv.mpr (e ▸ m)⟩

/-- There is no need to construct the permutation quotient. Pull a
shared column back one letter, then replace it by one of depth ≤n-1. -/
theorem Separate.lift (s : Separate δ S (Fintype.card Q))
    (sc : TransitiveAction δ) (ne : S.Nonempty)
    (h : run δ w x = run δ w y) :
    ∃ u : List A, u.length ≤ Fintype.card Q - 1 ∧ x ∈ inv δ S u ∧ y ∈ inv δ S u := by
  induction w generalizing x y with
  | nil =>
    simp only [run_nil] at h
    subst y
    obtain ⟨u,c,p⟩ := cover sc ne x
    exact ⟨u,c,p,p⟩
  | cons a w ih =>
    have pn : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
    obtain ⟨u,c,p,q⟩ := ih (x:=δ a x) (y:=δ a y) h
    have r : x ∈ inv δ S (a::u) := mem_inv.mpr (mem_inv (u:=u) (x:=δ a x) |>.mp p)
    have t : y ∈ inv δ S (a::u) := mem_inv.mpr (mem_inv (u:=u) (x:=δ a y) |>.mp q)
    obtain ⟨v,d,j⟩ := cover sc ne x
    have e := s (u:=a::u) (w:=v) (by rw [List.length_cons]; omega) (by omega) r j
    exact ⟨v,d,j,e ▸ t⟩

theorem overlap (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (hard : Hard δ X H)
    (cost : Fintype.card Q - 1 + v.length ≤ H)
    (drop : ∃ w, (go δ X w).card < X.card) :
    ∃ u w : List A, u.length ≤ Fintype.card Q ∧ w.length ≤ Fintype.card Q ∧
      ∃ x, x ∈ inv δ S u ∧ x ∈ inv δ S w ∧ inv δ S u ≠ inv δ S w := by
  by_contra! h
  have s : Separate δ S (Fintype.card Q) := h
  obtain ⟨w,c⟩ := drop
  apply (ne_of_lt c)
  apply card_image_iff.mpr
  intro x p y q e
  obtain ⟨u,d,a,b⟩ := s.lift sc ne e
  apply hard p q
  exact ⟨u++v,by rw [List.length_append]; omega, (col.inv u _ a).trans (col.inv u _ b).symm⟩

theorem Rigid.pinned (r : Rigid δ S T L) (col : collapse δ v S z)
    (deep : (v++w).length + u.length ≤ T) (time : T + v.length ≤ L)
    (m : run δ w z ∈ inv δ S u) :
    inv δ S ((v++w)++u) = S := by
  have sub : S ⊆ inv δ S ((v++w)++u) := by
    rw [inv_cat]
    intro x h
    exact mem_inv.mpr (by rw [run_cat,Function.comp_apply,col _ h]; exact m)
  refine Subset.antisymm ?_ sub
  intro x mx
  have l : ((v++w)++u).length + v.length ≤ L := by
    rw [List.length_append]; omega
  have e := r.equal col (u:=[]) (w:=(v++w)++u) (Nat.zero_le _) l
    (by rwa [inv_nil])
  rw [← e,inv_nil] at mx
  exact mx

#print axioms overlap

end Cerny149
