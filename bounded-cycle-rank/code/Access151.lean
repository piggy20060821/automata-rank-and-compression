/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Traces151

/-!
# Making a chosen output isolated by real prefixes
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


def Seen (δ : A → Q → Q) (S : Finset Q) (T : ℕ) (C : Finset Q) : Prop :=
  ∃ u : List A, u.length ≤ T ∧ C = inv δ S u

def Ready (δ : A → Q → Q) (B P₀ j₀ : ℕ) (R : Finset Q) : Prop :=
  ∃ w, w.length + j₀*B ≤ P₀ ∧ R = out δ w

def Loss (δ : A → Q → Q) (d : ℕ) : Prop :=
  ∀ a : A, Fintype.card Q ≤ (out δ [a]).card + d

theorem in_range : x ∈ out δ w ↔ ∃ y, run δ w y = x := by
  simp only [out,mem_go,mem_univ,true_and]

theorem left_sub (δ : A → Q → Q) (u w : List A) :
    out δ (u++w) ⊆ out δ w := by
  rw [out_append]
  exact go_sub .. 

theorem Loss.left (b : Loss δ d) (a : A) (w : List A) :
    (out δ w).card ≤ (out δ (a::w)).card + d := by
  let R := out δ [a]
  have sub : out δ w ⊆ out δ (a::w) ∪ go δ (univ \ R) w := by
    intro x m
    obtain ⟨y,rfl⟩ := in_range.mp m
    by_cases h : y ∈ R
    · apply mem_union_left
      change run δ w y ∈ out δ ([a]++w)
      rw [out_append]
      exact run_mem h _ _
    exact mem_union_right _ (run_mem (mem_sdiff.mpr ⟨mem_univ _,h⟩) _ _)
  have c := (card_le_card sub).trans (card_union_le ..)
  have e := go_le δ (univ \ R) w
  rw [card_sdiff_of_subset (subset_univ R),card_univ] at e
  have g : Fintype.card Q ≤ R.card + d := b a
  omega

variable {P₀ : ℕ} {H₀ : Finset Q → Prop}

theorem first_cut (b : Loss δ d)
    (before : ¬Alone H₀ (out δ w) x)
    (last : Alone H₀ (out δ (u++w)) x)
    (m : x ∈ out δ (u++w)) (c : u.length+w.length+n*B ≤ P₀) :
    ∃ X Y, Cut H₀ (Ready δ B P₀) d n (out δ w) x X Y := by
  induction u with
  | nil => exact (before (by simpa using last)).elim
  | cons a u ih =>
    rw [List.length_cons] at c
    have sub : out δ (a::u++w) ⊆ out δ (u++w) := left_sub δ [a] (u++w)
    by_cases t : Alone H₀ (out δ (u++w)) x
    · exact ih t (sub m) (by omega)
    exact ⟨out δ (u++w),out δ ((a::u)++w),
      ⟨u++w,by rw [List.length_append]; omega,rfl⟩,
      ⟨(a::u)++w,by rw [List.length_append,List.length_cons]; omega,rfl⟩,
      left_sub ..,sub,b.left a (u++w),m,t,last⟩

theorem start (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (sep : Separates δ S T) (b : Loss δ d) (dt : Fintype.card Q ≤ T)
    (cost : Fintype.card Q - 1 + v.length ≤ B)
    (need : Required δ S (P₀+T))
    (rig : Rigid δ S (P₀+T) (P₀+T+v.length)) :
    Process (Seen δ S T) (Ready δ B P₀) d where
  sep := by
    intro x y e
    obtain ⟨u,l,p,q⟩ := sep e
    exact ⟨_,⟨u,l,rfl⟩,p,q⟩
  hits := by
    rintro n R ⟨w,c,rfl⟩ C ⟨u,l,rfl⟩
    obtain ⟨x,m⟩ := need (w++u) (by rw [List.length_append]; omega)
    exact ⟨_,run_mem (mem_univ x) δ w,Cerny149.mem_inv.mpr
      (by simpa only [run_cat,Function.comp_apply] using m)⟩
  antichain := by
    rintro n R ⟨w,c,rfl⟩ C E ⟨u,l,rfl⟩ ⟨t,h,rfl⟩ sub x mx m
    have sub' : inv δ S (w++u) ⊆ inv δ S (w++t) := by
      rw [inv_cat,inv_cat]
      intro y q
      exact Cerny149.mem_inv.mpr
        (sub _ (run_mem (mem_univ y) _ _) (Cerny149.mem_inv.mp q))
    have e := rig.equal col (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega) sub'
    rw [inv_cat,inv_cat] at e
    obtain ⟨y,rfl⟩ := in_range.mp mx
    rw [← Cerny149.mem_inv,e,Cerny149.mem_inv]
    exact m
  peel := by
    rintro n R ⟨w,c,rfl⟩ x mx a
    obtain ⟨p,rfl⟩ := in_range.mp mx
    obtain ⟨u,l,e⟩ := sc.short z p
    obtain ⟨t,h,m⟩ := cover sc ne (run δ w p)
    obtain ⟨y,r⟩ := ne
    rw [Nat.succ_mul] at c
    apply first_cut b (u:=v++u) a
    · refine ⟨_,⟨t,by omega,rfl⟩,m,?_⟩
      have eq := rig.pinned (u:=w++t) (w:=u) col
        (by simp only [List.length_append];omega) le_rfl
        (by rw [e,inv_cat,Cerny149.mem_inv]; exact m)
      intro i mi j
      obtain ⟨q,rfl⟩ := in_range.mp mi
      have f : q ∈ inv δ S ((v++u)++(w++t)) := by
        rw [← List.append_assoc,inv_cat,Cerny149.mem_inv]; exact j
      rw [eq] at f
      rw [run_cat,Function.comp_apply,run_cat,Function.comp_apply,col q f,e]
    · exact in_range.mpr ⟨y,by
        rw [run_cat,Function.comp_apply,run_cat,Function.comp_apply,col y r,e]⟩
    · rw [List.length_append]; omega

#print axioms start

end Cerny151
