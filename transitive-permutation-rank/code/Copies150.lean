/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TestCounts150

/-!
# Saturated outputs cannot lose an old copy when a new one is made
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k j t H L B J K D T G N d s i r M U V : ℕ} {ε b : ℝ}
    {I : Type*} [Fintype I] {p : I → ℝ} {W : I → List A}

/-- No larger fibre yet, for any word through the horizon. -/
def Cap (δ : A → Q → Q) (k H : ℕ) :=
  ∀ w : List A, w.length ≤ H → ∀ z, (inv δ {z} w).card ≤ k

def Copies (δ : A → Q → Q) (k : ℕ) (u : List A) (Y : Finset Q) :=
  ∀ y ∈ Y, k ≤ (inv δ {y} u).card

def Large (δ : A → Q → Q) (k L : ℕ) :=
  ∃ w : List A, w.length ≤ L ∧ ∃ z, k ≤ (inv δ {z} w).card

theorem no_cap : ¬Cap δ k H ↔ Large δ (k+1) H := by
  unfold Cap Large
  push Not
  rfl

theorem inverse_size (δ : A → Q → Q) (S : Finset Q) (u : List A) :
    ∑ y ∈ S, (inv δ {y} u).card = (inv δ S u).card := by
  simpa [inv,sources] using sum_card_fiberwise_eq_card_filter univ S (run δ u)

theorem Copies.count (h : Copies δ k u Y) (S : Finset Q) (v : List A) :
    (sources δ Y v S).card * k ≤ (inv δ S (u++v)).card := by
  rw [inv_cat,← inverse_size]
  let E := sources δ Y v S
  have sub : E ⊆ inv δ S v := fun _ m ↦ Cerny149.mem_inv.mpr (mem_sources.mp m).2
  calc
    _ = ∑ _ ∈ E, k := by simp [E]
    _ ≤ ∑ y ∈ E, (inv δ {y} u).card :=
      sum_le_sum fun y m ↦ h y (mem_sources.mp m).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ Nat.zero_le _)

theorem Copies.after (h : Copies δ k u Y) (v : List A) :
    Copies δ k (u++v) (go δ Y v) := by
  intro z m
  obtain ⟨y,my,rfl⟩ := mem_go.mp m
  refine (h y my).trans (card_le_card ?_)
  intro x hx
  rw [Cerny149.mem_inv,mem_singleton,run_cat,Function.comp_apply]
  exact congrArg _ (mem_singleton.mp (Cerny149.mem_inv.mp hx))

theorem Copies.survive (h : Copies δ k u Y) (cap : Cap δ k H) (pos : 0 < k)
    (l : (u++v).length ≤ H) : (go δ Y v).card = Y.card := by
  apply card_image_of_injOn
  intro x mx y my e
  let S := sources δ Y v {run δ v x}
  have a := (h.count {run δ v x} v).trans (cap _ l _)
  have one : S.card ≤ 1 := Nat.le_of_mul_le_mul_right (a.trans_eq (one_mul k).symm) pos
  apply card_le_one.mp one x (mem_sources.mpr ⟨mx,mem_singleton_self _⟩) y
    (mem_sources.mpr ⟨my,mem_singleton.mpr e.symm⟩)

theorem Copies.add (h : Copies δ k u Y) (cap : Cap δ k H) (pos : 0 < k)
    (l : (u++v).length ≤ H) (m : k ≤ (inv δ {z} (u++v)).card)
    (miss : z ∉ go δ Y v) :
    ∃ Z, Z.card = Y.card+1 ∧ Copies δ k (u++v) Z := by
  refine ⟨insert z (go δ Y v),by rw [card_insert_of_notMem miss,h.survive cap pos l],?_⟩
  intro q mq
  rcases mem_insert.mp mq with rfl|h'
  · exact m
  exact h.after v _ h'

#print axioms Copies.add

end Cerny150
