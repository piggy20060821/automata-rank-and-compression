/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Square151
public import Access151

/-!
# Short binary tests generate an invariant real vector space
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


open Module

def space (δ : A → Q → Q) (S : Finset Q) (T : ℕ) :=
  Submodule.span ℝ { g | ∃ C, Seen δ S T C ∧ g = ones C }

def zone (δ : A → Q → Q) (S : Finset Q) := space δ S (Fintype.card Q)

theorem Seen.mem (h : Seen δ S T C) : ones C ∈ space δ S T :=
  Submodule.subset_span ⟨C,h,rfl⟩

theorem in_space (δ : A → Q → Q) (S : Finset Q) (c : w.length ≤ T) :
    ones (inv δ S w) ∈ space δ S T := Seen.mem ⟨w,c,rfl⟩

theorem space_mono (δ : A → Q → Q) (S : Finset Q) (h : T ≤ U) :
    space δ S T ≤ space δ S U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨w,c,rfl⟩,rfl⟩
  exact in_space _ _ (c.trans h)

theorem prep (δ : A → Q → Q) (S : Finset Q) (a : A) (u : List A) :
    ones (inv δ S u) ∘ δ a = ones (inv δ S (a::u)) := by
  funext x
  simp only [Function.comp_apply,ones,Cerny149.mem_inv,run_cons]

theorem shift (h : f ∈ space δ S T) (a : A) : f ∘ δ a ∈ space δ S (T+1) := by
  suffices space δ S T ≤ (space δ S (T+1)).comap (LinearMap.funLeft ℝ ℝ (δ a))
      from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨w,c,rfl⟩,rfl⟩
  change ones (inv δ S w) ∘ δ a ∈ space δ S (T+1)
  rw [prep]
  exact in_space _ _ (by rw [List.length_cons]; omega)

theorem space_stop (stop : space δ S (T+1) ≤ space δ S T) (u : List A) :
    ones (inv δ S u) ∈ space δ S T := by
  induction u with
  | nil => exact in_space _ _ (Nat.zero_le _)
  | cons a u ih => rw [← prep]; exact stop (shift ih a)

theorem test_mem (δ : A → Q → Q) (S : Finset Q) (w : List A) :
    ones (inv δ S w) ∈ zone δ S := by
  by_contra bad
  let n := Fintype.card Q
  have size (i : ℕ) (l : i ≤ n+1) : i ≤ finrank ℝ (space δ S i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have g : space δ S i < space δ S (i+1) := by
        refine ⟨space_mono _ _ (Nat.le_succ _),fun b ↦ bad ?_⟩
        exact space_mono δ S (show i ≤ n by omega) (space_stop b w)
      exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt g)
  have c : n+1 ≤ finrank ℝ (Q → ℝ) :=
    (size (n+1) le_rfl).trans (Submodule.finrank_le _)
  rw [finrank_pi] at c
  exact (Nat.not_succ_le_self n) c

theorem Seen.zone (h : Seen δ S T C) : ones C ∈ Cerny151.zone δ S := by
  obtain ⟨u,_,rfl⟩ := h
  exact test_mem δ S u 

theorem zone_shift (h : f ∈ zone δ S) (a : A) : f ∘ δ a ∈ zone δ S := by
  suffices space δ S (Fintype.card Q + 1) ≤ zone δ S from this (shift h a)
  apply Submodule.span_le.mpr
  rintro _ ⟨C,m,rfl⟩
  exact m.zone

theorem zone_word (h : f ∈ zone δ S) (w : List A) : f ∘ run δ w ∈ zone δ S := by
  induction w with
  | nil => exact h
  | cons a w ih => exact zone_shift ih a

def Rect (δ : A → Q → Q) (S : Finset Q) (x p y z : Q) : Prop :=
  ∀ f ∈ zone δ S, f x + f p = f y + f z

theorem Panel.rect (a : Panel (Seen δ S T) x p y z) (n : Fintype.card Q ≤ T) :
    Rect δ S x p y z := by
  intro f h
  unfold zone space at h
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨C,⟨w,c,rfl⟩,rfl⟩ := m
    exact a.balance (show Seen δ S T _ from ⟨w,c.trans n,rfl⟩)
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply]; linarith
  | smul c f _ hf => simp only [Pi.smul_apply,smul_eq_mul,← mul_add,hf]

theorem Rect.act (r : Rect δ S x p y z) (w : List A) :
    Rect δ S (run δ w x) (run δ w p) (run δ w y) (run δ w z) :=
  fun _ h ↦ r _ (zone_word h w)

#print axioms Panel.rect

end Cerny151
