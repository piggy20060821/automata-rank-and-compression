/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Library153

/-!
# One dimension count shared by all cuts of a word
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


open Module

def feature (Dct : Finset (Finset Q)) (C : Finset Q) (a : ↥Dct) : ℝ :=
  if a.val ⊆ C then 1 else 0

def coord (Dct : Finset (Finset Q)) (P : Finset Q) : (↥Dct → ℝ) →ₗ[ℝ] ℝ :=
  if a : P ∈ Dct then LinearMap.proj (φ:=fun _ : ↥Dct ↦ ℝ) ⟨P,a⟩ else 0

omit [Fintype Q] in
theorem coord_eval (m : P ∈ Dct) (C : Finset Q) :
    coord Dct P (feature Dct C) = if P ⊆ C then 1 else 0 := by
  rw [coord,dite_eq_left m]
  rfl

def tests (δ : A → Q → Q) (S : Finset Q) (Dct : Finset (Finset Q)) (h : ℕ) :=
  Submodule.span ℝ {f | ∃ C, Seen δ S h C ∧ f = feature Dct C}

theorem tests_inc (b : t ≤ h) : tests δ S Dct t ≤ tests δ S Dct h := by
  apply Submodule.span_mono
  rintro _ ⟨C,⟨v,c,rfl⟩,rfl⟩
  exact ⟨_,⟨v,c.trans b,rfl⟩,rfl⟩

def Flat (δ : A → Q → Q) (S : Finset Q) (Dct : Finset (Finset Q)) (h : ℕ) :=
  tests δ S Dct (h+1) ≤ tests δ S Dct h

theorem Flat.pass (f : Flat δ S Dct h) {L : (↥Dct → ℝ) →ₗ[ℝ] ℝ}
    (e : ∀ ⦃C⦄, Seen δ S h C → L (feature Dct C) = 0)
    (c : Seen δ S (h+1) C) : L (feature Dct C) = 0 := by
  have inc : tests δ S Dct h ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,d,rfl⟩
    exact LinearMap.mem_ker.mpr (e d)
  exact LinearMap.mem_ker.mp (inc (f (Submodule.subset_span ⟨C,c,rfl⟩)))

theorem Flat.old (f : Flat δ S Dct h) (c : Seen δ S (h+1) C)
    (m : P ∈ Dct) (s : P ⊆ C) : ∃ C', Seen δ S h C' ∧ P ⊆ C' := by
  by_contra! a
  have p : coord Dct P (feature Dct C) = 0 := by
    apply f.pass _ c
    intro B d
    rw [coord_eval m,ite_eq_right (a B d)]
  rw [coord_eval m,ite_eq_left s] at p
  exact one_ne_zero p

theorem flats (δ : A → Q → Q) (S : Finset Q) (Dct : Finset (Finset Q)) (l M : ℕ) :
    M ≤ ((Ico l (l+M)).filter (Flat δ S Dct)).card + Dct.card := by
  let f (t : ℕ) := finrank ℝ (tests δ S Dct t)
  have count (j : ℕ) :
      j ≤ ((Ico l (l+j)).filter (Flat δ S Dct)).card + f (l+j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (by omega)]
      have a : l+j ∉ Ico l (l+j) := by simp
      by_cases b : Flat δ S Dct (l+j)
      · have m : f (l+j) ≤ f (l+j+1) := Submodule.finrank_mono (tests_inc (by omega))
        rw [filter_insert,ite_eq_left b,card_insert_of_notMem (by simp [a])]
        omega
      have m : f (l+j) < f (l+j+1) :=
        Submodule.finrank_lt_finrank_of_lt ⟨tests_inc (by omega),b⟩
      rw [filter_insert,ite_eq_right b]
      omega
  have lim := Submodule.finrank_le (tests δ S Dct (l+M))
  rw [finrank_pi,Fintype.card_coe] at lim
  exact (count M).trans (Nat.add_le_add_left lim _)

#print axioms flats

end Cerny153
