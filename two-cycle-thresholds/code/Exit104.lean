/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Connected104

/-!
# Hitting the complement of a finite set with the original alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

variable {X A : Type*}

def run (δ : A → X → X) (w : List A) (x : X) := w.foldl (fun s a ↦ δ a s) x

@[simp] theorem run_nil (δ : A → X → X) (x : X) : run δ [] x = x := rfl

@[simp] theorem run_cons (δ : A → X → X) (a : A) (w : List A) (x : X) :
    run δ (a :: w) x = run δ w (δ a x) := rfl

theorem run_cat (δ : A → X → X) (v w : List A) :
    run δ (v ++ w) = run δ w ∘ run δ v := by
  funext x
  exact List.foldl_append

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + (k+1)

theorem tri_twice (k : ℕ) : 2 * tri k = k * (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_mul k (k+1+1),Nat.mul_succ k (k+1)]
    omega

theorem tri_formula (k : ℕ) : tri k = k * (k+1) / 2 := by
  rw [← tri_twice]
  omega

theorem tri_mono {a b : ℕ} (ab : a ≤ b) : tri a ≤ tri b := by
  rw [tri_formula,tri_formula]
  exact Nat.div_le_div_right (Nat.mul_le_mul ab (by omega))

theorem tri_add (a b : ℕ) : tri a + tri b ≤ tri (a+b) := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [tri,← Nat.add_assoc a b 1,tri]
    omega

variable [DecidableEq X] {δ : A → X → X} {S B : Finset X}

/-- Once an element leaves the specified sites, it never returns. -/
def NoReturn (δ : A → X → X) (S : Finset X) :=
  ∀ a x, δ a x ∈ S → x ∈ S

omit [DecidableEq X] in
theorem NoReturn.words (h : NoReturn δ S) (w : List A) (x : X) :
    run δ w x ∈ S → x ∈ S := by
  induction w generalizing x with
  | nil => exact id
  | cons a w ih => exact fun hx ↦ h a _ (ih _ hx)

/-- Some member of B can leave S in one more step than the number of vacancies.
The intermediate proof permits an arbitrary, even infinite, alphabet and ambient set. -/
theorem escape (reach : ∀ x ∈ S, ∃ w : List A, run δ w x ∉ S)
    (i : B ⊆ S) (ne : B.Nonempty) (j : ℕ) (lim : S.card ≤ B.card + j) :
    ∃ w : List A, w.length ≤ j+1 ∧ ∃ x ∈ B, run δ w x ∉ S := by
  have boundary (B : Finset X) (s : B ⊆ S) (n : B.Nonempty) :
      ∃ x ∈ B, ∃ a, δ a x ∉ B := by
    by_contra! h
    obtain ⟨x,hx⟩ := n
    obtain ⟨w,hw⟩ := reach x (s hx)
    apply hw
    apply s
    clear hw
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih => exact ih _ (h x hx a)
  induction j generalizing B with
  | zero =>
    obtain ⟨x,hx,a,ha⟩ := boundary B i ne
    have e := eq_of_subset_of_card_le i (by omega)
    exact ⟨[a],by simp,x,hx,fun t ↦ ha (e.symm ▸ t)⟩
  | succ j ih =>
    obtain ⟨x,hx,a,ha⟩ := boundary B i ne
    by_cases h : δ a x ∈ S
    · have i' := insert_subset h i
      have lim' : S.card ≤ (insert (δ a x) B).card + j := by
        rw [card_insert_of_notMem ha]
        omega
      obtain ⟨w,hw,y,hy,q⟩ := ih i' (insert_nonempty _ _) lim'
      rcases mem_insert.mp hy with rfl|u
      · exact ⟨a :: w,by simpa using hw,x,hx,q⟩
      exact ⟨w,by omega,y,u,q⟩
    exact ⟨[a],by simp,x,hx,h⟩

def live (δ : A → X → X) (S : Finset X) (w : List A) :=
  (S.image (run δ w)) ∩ S

theorem live_sub (δ : A → X → X) (S : Finset X) (w : List A) :
    live δ S w ⊆ S := inter_subset_right

theorem pay_sites (h : NoReturn δ S)
    (reach : ∀ x ∈ S, ∃ w : List A, run δ w x ∉ S)
    (j : ℕ) (lim : j ≤ S.card) :
    ∃ w : List A, w.length ≤ tri j ∧ (live δ S w).card + j ≤ S.card := by
  induction j with
  | zero =>
    exact ⟨[],le_rfl,by simpa using card_le_card (live_sub δ S [])⟩
  | succ j ih =>
    obtain ⟨v,hv,b⟩ := ih (by omega)
    by_cases extra : (live δ S v).card + (j+1) ≤ S.card
    · exact ⟨v,hv.trans (tri_mono (by omega)),extra⟩
    have ne : (live δ S v).Nonempty := card_pos.mp (by omega)
    obtain ⟨u,hu,x,hx,hout⟩ := escape reach (live_sub _ _ _) ne j (by omega)
    have cover : live δ S (v ++ u) ⊆ ((live δ S v).erase x).image (run δ u) := by
      intro y hy
      obtain ⟨hy',hys⟩ := mem_inter.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
      rw [run_cat, Function.comp_apply] at hys ⊢
      have nz : run δ v z ≠ x := fun e ↦ hout (e ▸ hys)
      have ok := mem_inter.mpr ⟨mem_image_of_mem (run δ v) hz,h.words u _ hys⟩
      exact mem_image.mpr ⟨_,mem_erase.mpr ⟨nz,ok⟩,rfl⟩
    have est := (card_le_card cover).trans card_image_le
    rw [card_erase_of_mem hx] at est
    exact ⟨v++u,by rw [List.length_append,tri]; omega,by omega⟩

end Cerny104
