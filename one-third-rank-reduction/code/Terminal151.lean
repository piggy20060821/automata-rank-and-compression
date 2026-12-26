/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cyclic151

/-!
# The final transient layer of a singular letter
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


open Function

omit [DecidableEq Q] in
theorem reaches_periodic (f : Q → Q) (x : Q) : f^[Fintype.card Q] x ∈ periodicPts f := by
  let n := Fintype.card Q
  by_contra h
  have no (i j : ℕ) (l : i < j) (c : j ≤ n) (e : f^[i] x = f^[j] x) : False := by
    have g : f^[i] x ∈ periodicPts f := by
      apply mk_mem_periodicPts (Nat.sub_pos_of_lt l)
      change f^[j-i] (f^[i] x) = f^[i] x
      rw [← iterate_add_apply,Nat.sub_add_cancel l.le,e]
    have p := periodic_step g (n-i)
    rw [← iterate_add_apply,Nat.sub_add_cancel (l.le.trans c)] at p
    exact h p
  let F (i : Fin (n+1)) := f^[i.val] x
  have inj : Injective F := by
    intro i j e
    ext
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (no _ _ l (by omega) e).elim
    · exact l
    exact (no _ _ l (by omega) e.symm).elim
  have g : Fintype.card (Fin (n+1)) ≤ n := Fintype.card_le_of_injective F inj
  rw [Fintype.card_fin] at g
  omega

theorem periodic_in (m : x ∈ periodicPts (δ a)) (k : ℕ) :
    x ∈ out δ (List.replicate k a) := by
  obtain ⟨y,_,e⟩ := ((bijOn_periodicPts (δ a)).iterate k).surjOn m
  exact in_range.mpr ⟨y,(jump _ _ _ _).trans e⟩

theorem final_layer (δ : A → Q → Q) (a : A) (ne : x ≠ y) (e : δ a x = δ a y) :
    ∃ w : List A, w.length + 1 ≤ Fintype.card Q ∧
      (w++[a] = a::w) ∧ (∀ z, z ∈ out δ (a::w) ↔ z ∈ periodicPts (δ a)) ∧
      ∃ x ∈ out δ w, x ∉ out δ (a::w) := by
  classical
  let P (k : ℕ) := ∀ x, (δ a)^[k] x ∈ periodicPts (δ a)
  have end' : P (Fintype.card Q) := reaches_periodic (δ a)
  let h : ∃ k, P k := ⟨_,end'⟩
  have t : P (Nat.find h) := Nat.find_spec h
  have s := Nat.find_min' h end'
  have nz : Nat.find h ≠ 0 := by
    intro r
    rw [r] at t
    exact ne ((bijOn_periodicPts (δ a)).injOn (t x) (t y) e)
  obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero nz
  rw [f] at s t
  have b : ¬ P k := Nat.find_min h (by omega)
  unfold P at b
  push Not at b
  obtain ⟨i,ni⟩ := b
  have eq (z : Q) : z ∈ out δ (a::List.replicate k a) ↔ z ∈ periodicPts (δ a) := by
    rw [← List.replicate_succ]
    refine ⟨fun m ↦ ?_,fun m ↦ periodic_in m _⟩
    obtain ⟨j,rfl⟩ := in_range.mp m
    rw [jump]
    exact t j
  exact ⟨List.replicate k a,by simpa using s,
    by rw [← List.replicate_succ',List.replicate_succ],eq,
    _,in_range.mpr ⟨i,jump _ _ _ _⟩,fun r ↦ ni ((eq _).mp r)⟩

structure Tail (δ : A → Q → Q) (S : Finset Q) (a : A) (w : List A)
    (x y p q : Q) : Prop where
  x_in : x ∈ out δ w
  y_in : y ∈ out δ w
  x_out : x ∉ out δ (a::w)
  y_out : y ∉ out δ (a::w)
  p_cyc : p ∈ periodicPts (δ a)
  q_cyc : q ∈ periodicPts (δ a)
  endset : ∀ z, z ∈ out δ (a::w) ↔ z ∈ periodicPts (δ a)
  folds : Folds δ S a x y p q ∨ Folds δ S a x q p y

theorem Window.tail (b : Window δ S N T) (large : Fintype.card Q ≤ N)
    (ne : i ≠ j) (e : δ a i = δ a j) :
    ∃ w : List A, w.length + 1 ≤ Fintype.card Q ∧
      ∃ x y p q, Tail δ S a w x y p q := by
  obtain ⟨w,l,r,H,x,m,k⟩ := final_layer δ a ne e
  have cx := run_mem m δ [a]
  rw [← out_append,r] at cx
  obtain ⟨p,cp,f⟩ := (bijOn_periodicPts (δ a)).surjOn ((H _).mp cx)
  have sub : out δ (a::w) ⊆ out δ w := left_sub δ [a] w
  have hp := (H _).mpr cp
  have diff : x ≠ p := fun u ↦ k (u.symm ▸ hp)
  obtain ⟨y,q,t⟩ := b.fold diff f.symm
  have act := (b.whole (w++[a]) (by simp;omega)).both
  have my := act rfl t m (sub hp)
  have mq := act rfl t.swap (sub hp) m
  have g : y ∉ out δ (a::w) ∨ q ∉ out δ (a::w) := by
    by_contra! v
    exact t.four.pz ((bijOn_periodicPts (δ a)).injOn
      ((H _).mp v.1) ((H _).mp v.2) t.two)
  refine ⟨w,l,?_⟩
  rcases g with ny|nq
  · have cq : q ∈ out δ (a::w) := by
      by_contra nq
      exact (two_lost sub (b.loss.left a w) m k my ny t.four.xp mq nq).elim
        t.four.xz.symm t.four.pz.symm
    exact ⟨x,y,p,q,m,my,k,ny,cp,(H _).mp cq,H,Or.inl t⟩
  have cy : y ∈ out δ (a::w) := by
    by_contra ny
    exact (two_lost sub (b.loss.left a w) m k my ny t.four.xp mq nq).elim
      t.four.xz.symm t.four.pz.symm
  exact ⟨x,q,p,y,m,mq,k,nq,cp,(H _).mp cy,H,Or.inr t⟩

#print axioms Window.tail

end Cerny151
