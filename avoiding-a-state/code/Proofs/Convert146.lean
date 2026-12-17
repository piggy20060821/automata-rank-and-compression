/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Guards146

/-!
# An uncompressed prefix becomes a certificate for many outputs at once
-/

@[expose] public section

noncomputable section

namespace Cerny146

open Finset Cerny104 Cerny105 Cerny112

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {S P X Y D G Z : Finset Q} {x y z : Q} {a : A} {u v w : List A}
    {s t c d j k m n r h b g : ℕ}

def Inward (δ : A → Q → Q) (P : Finset Q) := ∀ x, ∃ z, run δ z x ∈ P

def near (δ : A → Q → Q) (P : Finset Q) (d : ℕ) : Finset Q := by
  classical
  exact univ.filter fun x ↦ ∃ z : List A, z.length ≤ d ∧ run δ z x ∈ P

section
omit [DecidableEq Q]

theorem mem_near : x ∈ near δ P d ↔ ∃ z : List A, z.length ≤ d ∧ run δ z x ∈ P := by
  classical
  simp [near]

theorem near_contains (δ : A → Q → Q) (P : Finset Q) (d : ℕ) :
    P ⊆ near δ P d := fun _ m ↦ mem_near.mpr ⟨[],Nat.zero_le d,m⟩

theorem near_inc (h : d ≤ n) : near δ P d ⊆ near δ P n := by
  intro x hx
  obtain ⟨z,e,m⟩ := mem_near.mp hx
  exact mem_near.mpr ⟨z,e.trans h,m⟩

theorem near_step (h : δ a x ∈ near δ P d) : x ∈ near δ P (d+1) := by
  obtain ⟨z,e,m⟩ := mem_near.mp h
  exact mem_near.mpr ⟨a::z,Nat.succ_le_succ e,m⟩

theorem near_all (s : near δ P (d+1) ⊆ near δ P d) (w : List A)
    (m : run δ w x ∈ P) : x ∈ near δ P d := by
  induction w generalizing x with
  | nil => exact near_contains _ _ _ m
  | cons a w ih => exact s (near_step (ih (x:=δ a x) m))

theorem near_bound (ri : Inward δ P) (d : ℕ) :
    min (Fintype.card Q) (P.card+d) ≤ (near δ P d).card := by
  induction d with
  | zero =>
    rw [add_zero]
    exact (min_le_right _ _).trans (card_le_card (near_contains _ _ _))
  | succ d ih =>
    by_cases s : near δ P (d+1) ⊆ near δ P d
    · have sub : univ ⊆ near δ P (d+1) := by
        intro x _
        obtain ⟨w,m⟩ := ri x
        exact near_inc (Nat.le_succ _) (near_all s w m)
      rw [← card_univ]
      exact (min_le_left _ _).trans (card_le_card sub)
    have lt := card_lt_card (show near δ P d ⊂ near δ P (d+1) from
      ⟨near_inc (Nat.le_succ _),s⟩)
    omega

end

theorem many_near (ri : Inward δ P) (n₀ : P.card+d ≤ Fintype.card Q)
    (e : c + (out δ v).card = Fintype.card Q) :
    P.card+d ≤ c + (out δ v ∩ near δ P d).card := by
  have lo := near_bound ri d
  have up := card_le_univ (out δ v ∪ near δ P d)
  have eq := card_inter_add_card_union (out δ v) (near δ P d)
  omega

theorem convert (length : v.length ≤ t)
    (stable : ∀ u : List A, u.length ≤ d → (out δ v).card ≤ (go δ (out δ v) u).card) :
    Guard δ P (out δ v ∩ near δ P d) v (t+d) := by
  refine ⟨by omega,?_⟩
  intro b miss
  obtain ⟨x,hx,nx⟩ := not_subset.mp miss
  obtain ⟨mx,e⟩ := mem_inter.mp hx
  obtain ⟨u,c,mu⟩ := mem_near.mp e
  refine ⟨b++v++u,by simp only [List.length_append]; omega,?_⟩
  intro sub
  have hit := sub mu
  rw [out_append] at hit
  obtain ⟨y,hy,ey⟩ := mem_go.mp hit
  have hy' : y ∈ out δ v := by
    rw [out_append] at hy
    exact go_sub _ _ _ hy
  have eq := go_inj (stable u c) hy' mx ey
  exact nx (eq ▸ hy)

#print axioms convert

end Cerny146
