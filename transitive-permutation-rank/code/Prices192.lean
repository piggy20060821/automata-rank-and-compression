/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Near192

/-!
# A finite list of candidate readings and minima at fixed cost
-/

@[expose] public section

noncomputable section

namespace Cerny192

open Finset Cerny104 Cerny105 Cerny110 Cerny123
open scoped Classical

namespace Many

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {C D F S T : Finset Q} {w u v p z : List A} {L n k : ℕ} {α β h e : ℝ}
    {a : List A} {f : Q → ℝ} {b q K l m t : ℕ} {ρ σ ε : ℝ}

open Cerny192.Game Cerny191.Two
variable {I J : Type*} [Fintype I] [Fintype J]

variable {π : I → ℝ}

def prices (R : I → Finset Q) (π : I → ℝ) (K : ℕ) : Finset ℝ := by
  classical
  exact univ.image fun x : I → Fin (K+1) ↦ ∑ i, coeff R π i * (x i).val

omit [DecidableEq Q] [Fintype Q] in
theorem prices_card (R : I → Finset Q) (π : I → ℝ) (K : ℕ) :
    (prices R π K).card ≤ (K+1)^Fintype.card I := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin]

omit [Fintype Q] in
theorem prices_mem {R : I → Finset Q} (π : I → ℝ) (all : ∀ i, digits R S i ≤ K) :
    test S (origin R π) ∈ prices R π K := by
  rw [origin_count]
  exact mem_image.mpr ⟨fun i ↦ ⟨digits R S i,Nat.lt_succ_of_le (all i)⟩,mem_univ _,rfl⟩

theorem minimum_pre (δ : A → Q → Q) (f : Q → ℝ) (F : Finset Q) (n : ℕ) :
    ∃ v : List A, v.length ≤ n ∧
      ∀ u : List A, u.length ≤ n → test (pre δ v F) f ≤ test (pre δ u F) f := by
  have mem (u : List A) (short : u.length ≤ n) : pre δ u F ∈ deck δ {F} n :=
    mem_deck.mpr ⟨F,mem_singleton_self _,u,short,rfl⟩
  obtain ⟨S,hS,least⟩ := exists_min_image (deck δ {F} n)
    (fun S ↦ test S f) ⟨_,mem [] (by simp)⟩
  obtain ⟨G,hg,v,hv,rfl⟩ := mem_deck.mp hS
  have := mem_singleton.mp hg
  subst G
  exact ⟨v,hv,fun u hu ↦ least _ (mem u hu)⟩

#print axioms minimum_pre
#print axioms prices_card

end Many

end Cerny192
