/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import CoverageBounds

/-!
# Packing disjoint trajectories for the delayed binary tests
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Binary

open Finset Cerny104 Cerny105
open scoped Classical

variable {V : Type*} [DecidableEq V] {j : ℕ}

def path (fs : List (V → V)) (x : V) : Finset V :=
  (fs.map (fun f ↦ f x)).toFinset

theorem path_card (fs : List (V → V)) (x : V) : (path fs x).card ≤ fs.length := by
  unfold path
  exact (List.toFinset_card_le _).trans_eq (List.length_map _)

theorem path_degree [Fintype V] {fs : List (V → V)}
    (inj : ∀ f ∈ fs, Function.Bijective f) (y : V) :
    (univ.filter fun x ↦ y ∈ path fs x).card ≤ fs.length := by
  let : Nonempty V := ⟨y⟩
  let w := fs.map (fun f ↦ Function.invFun f y)
  have sub : (univ.filter fun x ↦ y ∈ path fs x) ⊆ w.toFinset := by
    intro x hx
    obtain ⟨f,hf,e⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp hx).2)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨f,hf,by rw [← e]; exact Function.leftInverse_invFun (inj _ hf).1 x⟩)
  exact (card_le_card sub).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

theorem pack_disjoint [Fintype V] (D : V → Finset V)
    (size : ∀ x, (D x).card ≤ j)
    (degree : ∀ y, (univ.filter fun x ↦ y ∈ D x).card ≤ j) (S : Finset V) :
    ∃ P ⊆ S, S.card ≤ P.card*(j^2+1) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint (D x) (D y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|⟨x,hx⟩
    · exact ⟨∅,Subset.refl _,by simp,by simp⟩
    let N := insert x ((D x).biUnion fun u ↦ univ.filter fun y ↦ u ∈ D y)
    have lim : N.card ≤ j^2+1 := by
      have e := (card_biUnion_le_card_mul (D x)
        (fun u ↦ univ.filter fun y ↦ u ∈ D y) j (fun u _ ↦ degree u)).trans
          (Nat.mul_le_mul_right j (size x))
      rw [sq]
      exact (card_insert_le ..).trans (Nat.add_le_add_right e 1)
    have cn : x ∈ N := mem_insert_self ..
    have sub : S \ N ⊂ S := ⟨sdiff_subset,fun e ↦ (mem_sdiff.mp (e hx)).2 cn⟩
    obtain ⟨P,hP,cap,pair⟩ := ih (S \ N) sub
    have away (y) (hy : y ∈ P) : Disjoint (D x) (D y) := by
      apply disjoint_left.mpr
      intro u ux uy
      exact (mem_sdiff.mp (hP hy)).2 (mem_insert_of_mem (mem_biUnion.mpr
        ⟨u,ux,mem_filter.mpr ⟨mem_univ _,uy⟩⟩))
    have out : x ∉ P := fun h ↦ (mem_sdiff.mp (hP h)).2 cn
    refine ⟨insert x P,insert_subset hx (hP.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem out,Nat.succ_mul]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add cap lim)
    intro a ha b hb ne
    rcases mem_insert.mp ha with rfl|la <;> rcases mem_insert.mp hb with rfl|lb
    · contradiction
    · exact away _ lb
    · exact (away _ la).symm
    exact pair _ la _ lb ne

end Binary
end Cerny195
