/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Augmentation104

/-!
# Commuting operators, congruence simplicity and physical lengths
-/

@[expose] public section

noncomputable section

namespace Cerny104

open Finset

namespace Augmentation

variable {Q A K : Type*} [DecidableEq Q] [Fintype Q] [Field K]

/-- An operator acting after a letter can also be applied before it, possibly
using a different member of the family. The direction of the identity matters. -/
def Transport (δ : A → Q → Q) (D : Set (Op Q K)) :=
  ∀ a, ∀ B ∈ D, ∃ C ∈ D, ∀ v, B (action K (δ a) v) = action K (δ a) (C v)

def OffPairs (D : Set (Op Q K)) :=
  ∀ x y, x ≠ y → ∃ B ∈ D, ∀ l : K, B (diff K x y) ≠ l • diff K x y

open scoped Classical in
def supp (D : Set (Op Q K)) (x y : Q) : Finset Q :=
  insert x (insert y (univ.filter fun z ↦ ∃ B ∈ D, (B (diff K x y)).val z ≠ 0))

variable {δ : A → Q → Q} {D : Set (Op Q K)} {x y z : Q}

theorem support_mem : z ∈ supp D x y ↔
    z = x ∨ z = y ∨ ∃ B ∈ D, (B (diff K x y)).val z ≠ 0 := by
  classical
  simp [supp]

theorem supp_link (D : Set (Op Q K)) (x y t : Q) :
    supp D x t ⊆ supp D x y ∪ supp D y t := by
  intro z hz
  rw [mem_union,support_mem,support_mem]
  rcases support_mem.mp hz with rfl|rfl|⟨B,hB,nz⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  by_cases e : (B (diff K x y)).val z = 0
  · refine Or.inr (Or.inr (Or.inr ⟨B,hB,?_⟩))
    intro q
    rw [← diff_add x y t,map_add,Submodule.coe_add,Pi.add_apply,e,q,add_zero] at nz
    exact nz rfl
  exact Or.inl (Or.inr (Or.inr ⟨B,hB,e⟩))

theorem supp_move (tr : Transport δ D) (a : A) (x y : Q) :
    supp D (δ a x) (δ a y) ⊆ (supp D x y).image (δ a) := by
  intro z hz
  rcases support_mem.mp hz with rfl|rfl|⟨B,hB,nz⟩
  · exact mem_image_of_mem _ (support_mem.mpr (Or.inl rfl))
  · exact mem_image_of_mem _ (support_mem.mpr (Or.inr (Or.inl rfl)))
  obtain ⟨C,hC,e⟩ := tr a B hB
  rw [← action_diff,e] at nz
  obtain ⟨t,nt,et⟩ := action_support _ _ nz
  exact mem_image.mpr ⟨t,support_mem.mpr (Or.inr (Or.inr ⟨C,hC,nt⟩)),et⟩

theorem supp_large (off : OffPairs D) (ne : x ≠ y) : 3 ≤ (supp D x y).card := by
  classical
  obtain ⟨B,hB,free⟩ := off _ _ ne
  have third : ∃ z, z ≠ x ∧ z ≠ y ∧ (B (diff K x y)).val z ≠ 0 := by
    by_contra! h
    exact free _ (on_line _ ne h)
  obtain ⟨z,zx,zy,live⟩ := third
  have small : insert z ({x,y} : Finset Q) ⊆ supp D x y := by
    intro t ht
    rcases mem_insert.mp ht with rfl|u
    · exact support_mem.mpr (.inr (.inr ⟨B,hB,live⟩))
    rcases mem_insert.mp u with rfl|r
    · exact support_mem.mpr (.inl rfl)
    exact support_mem.mpr (.inr (.inl (mem_singleton.mp r)))
  have b := card_le_card small
  rw [card_insert_of_notMem (by simp [zx,zy]),card_pair ne] at b
  exact b

theorem intervals (tr : Transport δ D) (off : OffPairs D) : Intervals δ (supp D) 3 where
  diag x := by
    intro z hz
    simpa [support_mem] using hz
  link := supp_link D
  move := supp_move tr
  large _ _ ne := supp_large off ne

def Commutes (δ : A → Q → Q) (B : Op Q K) :=
  ∀ a v, B (action K (δ a) v) = action K (δ a) (B v)

def Nonscalar (B : Op Q K) := ¬∃ l : K, ∀ v, B v = l • v

variable {B : Op Q K}

/-- In a simple state action, a commuting map with one difference eigenvector is scalar. -/
theorem simple_off (si : Simple δ) (c : Commutes δ B) (nr : Nonscalar B) :
    OffPairs {B} := by
  intro x y ne
  refine ⟨B,Set.mem_singleton _,?_⟩
  intro l E
  let r := fun u v : Q ↦ B (diff K u v) = l • diff K u v
  have eq : Equivalence r := by
    constructor
    · intro p
      simp [r]
    · intro p q e
      unfold r at *
      rw [diff_symm p q,map_neg,e,smul_neg]
    intro p q t a b
    unfold r at *
    rw [← diff_add p q t,map_add,a,b,smul_add]
  have st : ∀ a u v, r u v → r (δ a u) (δ a v) := by
    intro a u v e
    unfold r at *
    rw [← action_diff,c,e,map_smul]
  have all : ∀ u v, r u v := si _ eq st ⟨x,y,ne,E⟩
  exact nr ⟨l,scalar_from_pairs B l all⟩

theorem single_transport (c : Commutes δ B) : Transport δ {B} := by
  intro a b h
  rw [Set.mem_singleton_iff.mp h]
  exact ⟨B,Set.mem_singleton _,c a⟩

theorem commuting_intervals (si : Simple δ) (c : Commutes δ B) (nr : Nonscalar B) :
    Intervals δ (supp {B}) 3 := intervals (single_transport c) (simple_off si c nr)

theorem simple_commuting_rank [Nonempty Q] (si : Simple δ) (sync : Sync δ)
    (c : Commutes δ B) (nr : Nonscalar B) (k : ℕ) (hk : k < Fintype.card Q) :
    ∃ w : List A, w.length ≤ tri (min ((Fintype.card Q-1)/2) ((k+1)/2)) ∧
      rk δ w + k ≤ Fintype.card Q :=
  (commuting_intervals si c nr).rank_triangle sync le_rfl k hk

theorem simple_commuting_reset [Nonempty Q] (si : Simple δ) (sync : Sync δ)
    (c : Commutes δ B) (nr : Nonscalar B) :
    ∃ w : List A, w.length ≤ tri ((Fintype.card Q-1)/2) ∧
      ∀ x y, run δ w x = run δ w y :=
  let i := commuting_intervals si c nr
  Family.reset_triangle i.stable sync i.gap le_rfl

end Augmentation

#print axioms Augmentation.simple_commuting_rank
#print axioms Augmentation.simple_commuting_reset

end Cerny104

