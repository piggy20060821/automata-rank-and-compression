/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Common116

/-!
# Pulling an arbitrary word image inside a selected image
-/

@[expose] public section

noncomputable section

namespace Cerny116

open Finset Cerny104 Cerny105 Cerny110 Cerny114

variable {Q A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {X Y Z U V W S T : Finset Q} {x y z : Q} {u v w : List A}
    {n m r t i j k h l d e b s L B D : ℕ}

variable [Fintype Q] {T' E : ℕ → Finset Q} {J : Finset ℕ}

/-- A supporting image has been genuinely paid for by v. -/
def Absorbs (δ : A → Q → Q) (t b : ℕ) : Prop :=
  ∀ (v : List A), v.length ≤ t → ∀ y : Q,
    ∃ w : List A, w.length ≤ b ∧ run δ w y ∈ go δ (out δ v) w

theorem Covers.absorbs (C : Covers δ x b t) : Absorbs δ t b := by
  intro v c y
  obtain ⟨w,d,e,m⟩ := C y
  exact ⟨w,d,by rw [e,← out_append]; exact m _ c⟩

theorem omit_of_unattached (sc : TransitiveAction δ) (E : Exclude δ k l)
    (no : ¬ Absorbs δ t (Fintype.card Q - 1 + l)) :
    Exclude δ (k+1) (t + (Fintype.card Q - 1 + l)) := by
  by_contra f
  obtain ⟨_,h⟩ := obstruction sc E f
  exact no h.absorbs

def Steps (δ : A → Q → Q) : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, L => ∃ t l, t + (Fintype.card Q - 1 + l) ≤ L ∧
      ¬ Absorbs δ t (Fintype.card Q - 1 + l) ∧ Steps δ k l

theorem Steps.exclude (sc : TransitiveAction δ) (E : Steps δ k L) :
    Exclude δ k L := by
  induction k generalizing L with
  | zero =>
    intro S h
    exact ⟨[],by simp,by simp [card_eq_zero.mp (by omega : S.card = 0)]⟩
  | succ k ih =>
    rw [Steps] at E
    obtain ⟨_,_,h,c,f⟩ := E
    exact (omit_of_unattached sc (ih f) c).mono le_rfl h

theorem Steps.rank (sc : TransitiveAction δ) (E : Steps δ k L)
    (sz : 0 < Fintype.card Q) (v : List A) :
    ∃ w : List A, (out δ w).card ≤ (out δ v).card ∧
      w.length ≤ (Fintype.card Q - max (out δ v).card (Fintype.card Q/(k+1)))*L +
        (Fintype.card Q/(k+1) - (out δ v).card) * (Fintype.card Q).choose 2 := by
  have h := (E.exclude sc).breaks.pay sz v
  rwa [min_eq_left (Nat.div_le_self ..)] at h

/-- No common output is required here. The new word literally carries all of
X into the moving image paid for by v. Length includes each separate attachment.
It is enough to have time through the last start, not through its finish. -/
theorem Absorbs.carry (H : Absorbs δ t b)
    (paid : v.length + (k-1)*b ≤ t)
    (count : (X \ out δ v).card ≤ k) :
    ∃ u : List A, u.length ≤ k*b ∧ go δ X u ⊆ out δ (v++u) := by
  induction k generalizing X v with
  | zero =>
    have e : X \ out δ v = ∅ := card_eq_zero.mp (by omega)
    exact ⟨[],by simp,by simpa using sdiff_eq_empty_iff_subset.mp e⟩
  | succ k ih =>
    rw [Nat.add_sub_cancel] at paid
    by_cases empty : X \ out δ v = ∅
    · exact ⟨[],by simp,by simpa using sdiff_eq_empty_iff_subset.mp empty⟩
    obtain ⟨x,mx⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨w,c,m⟩ := H v (by omega) x
    have sub : go δ X w \ out δ (v++w) ⊆ go δ ((X \ out δ v).erase x) w := by
      intro y my
      rw [out_append] at my
      obtain ⟨e,j⟩ := mem_sdiff.mp my
      obtain ⟨z,h,rfl⟩ := mem_go.mp e
      refine mem_go.mpr ⟨z,mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨h,?_⟩⟩,rfl⟩
      · rintro rfl
        exact j m
      · exact fun he ↦ j (run_mem he δ w)
    have small := (card_le_card sub).trans (go_le ..)
    have sz := card_erase_add_one mx
    by_cases last : k = 0
    · exact ⟨w,by simpa [last] using c,
        sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))⟩
    have le : (k-1)*b + b = k*b := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
    obtain ⟨u,d,h⟩ := ih (v:=v++w) (X:=go δ X w)
      (by rw [List.length_append]; omega) (by omega)
    exact ⟨w++u,by rw [List.length_append,Nat.succ_mul]; omega,by
      rw [← List.append_assoc,go_append]; exact h⟩

#print axioms Steps.rank
#print axioms Absorbs.carry

end Cerny116
