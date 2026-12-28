/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Overlap149

/-!
# A first letter of equality forces two different traces on the omitted set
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

/-- Pull columns back one key at a time, starting with the rightmost. -/
theorem first_equal (neq : inv δ S u ≠ inv δ S w)
    (e : inv δ S (v++u) = inv δ S (v++w)) :
    ∃ (a : A) (p q : List A), p.length ≤ v.length + u.length ∧
      q.length ≤ v.length + w.length ∧ inv δ S p ≠ inv δ S q ∧
      inv δ S ([a]++p) = inv δ S ([a]++q) := by
  induction v with
  | nil => exact (neq e).elim
  | cons a v ih =>
    by_cases h : inv δ S (v++u) = inv δ S (v++w)
    · obtain ⟨i,p,q,b,c,r,t⟩ := ih h
      exact ⟨i,p,q,by rw [List.length_cons]; omega,by rw [List.length_cons]; omega,r,t⟩
    exact ⟨a,v++u,v++w,by rw [List.length_cons,List.length_append]; omega,
      by rw [List.length_cons,List.length_append]; omega,h,e⟩

theorem erased (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (hard : Hard δ X H)
    (cost : Fintype.card Q - 1 + v.length ≤ H)
    (drop : ∃ w, (go δ X w).card < X.card)
    (r : Rigid δ S T L) (depth : 2*(Fintype.card Q+v.length) ≤ T)
    (time : T+v.length ≤ L) :
    ∃ (a : A) (p q : List A), p.length ≤ 2*(Fintype.card Q+v.length) ∧
      q.length ≤ 2*(Fintype.card Q+v.length) ∧ inv δ S p ≠ inv δ S q ∧
      inv δ S ([a]++p) = inv δ S ([a]++q) := by
  obtain ⟨u,w,b,c,x,m,h,d⟩ := overlap sc ne col hard cost drop
  obtain ⟨t,g,e⟩ := sc.short z x
  have eq : inv δ S ((v++t)++u) = inv δ S ((v++t)++w) := by
    rw [r.pinned col (by rw [List.length_append]; omega) time (by rwa [e]),
        r.pinned col (by rw [List.length_append]; omega) time (by rwa [e])]
  obtain ⟨a,p,q,j,k,f,l⟩ := first_equal d eq
  rw [List.length_append] at j k
  exact ⟨a,p,q,by omega,by omega,f,l⟩

theorem missed (e : inv δ S ([a]++u) = inv δ S ([a]++w)) :
    Disjoint (out δ [a]) (inv δ S u \ inv δ S w) := by
  apply disjoint_left.mpr
  intro x m h
  obtain ⟨y,_,rfl⟩ := mem_go.mp m
  obtain ⟨b,c⟩ := mem_sdiff.mp h
  rw [inv_cat,inv_cat] at e
  apply c
  have z : y ∈ inv δ (inv δ S u) [a] := mem_inv.mpr b
  rw [e] at z
  exact mem_inv.mp z

def Hit (δ : A → Q → Q) (w : List A) (P : Finset Q) : Prop :=
  ∃ x ∈ out δ w, x ∈ P

theorem no_hit (δ : A → Q → Q) (S : Finset Q) (v u w : List A) :
    ¬Hit δ v (inv δ S u \ inv δ S w) ↔ inv δ S (v++u) ⊆ inv δ S (v++w) := by
  rw [inv_cat,inv_cat]
  constructor
  · intro a x p
    by_contra h
    exact a ⟨run δ v x,run_mem (mem_univ _) ..,mem_sdiff.mpr
      ⟨mem_inv.mp p,fun z ↦ h (mem_inv.mpr z)⟩⟩
  rintro a ⟨y,m,t⟩
  obtain ⟨x,_,rfl⟩ := mem_go.mp m
  obtain ⟨p,q⟩ := mem_sdiff.mp t
  exact q (mem_inv.mp (a (mem_inv.mpr p)))

theorem Rigid.both (r : Rigid δ S T L) (col : collapse δ v S z)
    (du : w₀.length + u.length ≤ T) (dw : w₀.length + w.length ≤ T) (l : T+v.length ≤ L)
    (m : Hit δ w₀ (inv δ S u \ inv δ S w)) :
    Hit δ w₀ (inv δ S w \ inv δ S u) := by
  by_contra n
  have e := r.equal col (show (w₀++w).length ≤ T by rwa [List.length_append])
    (show (w₀++u).length + v.length ≤ L by rw [List.length_append]; omega)
    ((no_hit ..).mp n)
  exact ((no_hit ..).mpr e.ge) m

#print axioms erased
#print axioms Rigid.both

end Cerny149
