/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Groups152

/-!
# Finite sections of the integer line with finitely many allowed differences
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset

variable {T U V : Finset ℕ} {D : Finset ℤ} {a i j r t s m k n q : ℕ}

def acc (a : ℕ) (D : Finset ℤ) (r : ℕ) (f : ↥D → Fin (r+1)) : ℤ :=
  a + ∑ d : ↥D, (f d).val * d.val

def box (T : Finset ℕ) (a : ℕ) (D : Finset ℤ) (r : ℕ) :=
  T.filter (fun t : ℕ ↦ (t : ℤ) ∈ univ.image (acc a D r))

theorem box_mem : t ∈ box T a D r ↔ t ∈ T ∧ ∃ f, acc a D r f = (t:ℤ) := by
  simp [box]

theorem box_sub : box T a D r ⊆ T := filter_subset .. 

theorem box_center (w : a ∈ T) : a ∈ box T a D r := by
  refine box_mem.mpr ⟨w,fun _ ↦ ⟨0,by omega⟩,?_⟩
  simp [acc]

theorem box_size (T : Finset ℕ) (a : ℕ) (D : Finset ℤ) (r : ℕ) :
    (box T a D r).card ≤ (r+1)^D.card := by
  have s : (box T a D r).image Nat.cast ⊆ univ.image (acc a D r) := by
    intro z t
    obtain ⟨j,m,rfl⟩ := mem_image.mp t
    exact (mem_filter.mp m).2
  have c := (card_le_card s).trans card_image_le
  rwa [card_image_of_injective _ (Nat.cast_injective (R:=ℤ)),card_univ,Fintype.card_fun,
       Fintype.card_fin,Fintype.card_coe] at c

theorem box_mono (h : r ≤ s) : box T a D r ⊆ box T a D s := by
  intro t m
  obtain ⟨p,f,e⟩ := box_mem.mp m
  exact box_mem.mpr ⟨p,fun d ↦ ⟨(f d).val,Nat.lt_of_lt_of_le (f d).isLt (by omega)⟩,e⟩

theorem box_step (l : i ∈ box T a D r) (m : j ∈ T) (e : (j:ℤ)-i ∈ D) :
    j ∈ box T a D (r+1) := by
  obtain ⟨_,f,b⟩ := box_mem.mp l
  let u : ↥D := ⟨(j:ℤ)-i,e⟩
  let g (d : ↥D) : Fin (r+1+1) :=
    ⟨(f d).val + if d = u then 1 else 0,by have := (f d).isLt; split <;> omega⟩
  refine box_mem.mpr ⟨m,g,?_⟩
  have t (d : ↥D) : ((g d).val:ℤ) * d.val =
      (f d).val * d.val + if d = u then d.val else 0 := by
    by_cases h : d = u <;> simp [g,h,add_mul]
  unfold acc at b ⊢
  simp only [t,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  change (a:ℤ) + (_ + ((j:ℤ)-i)) = j
  omega

#print axioms box_step

end Cerny152
