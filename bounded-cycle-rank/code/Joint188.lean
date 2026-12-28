/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Rows188

/-!
# One physical continuation prices every bit and its opposite simultaneously
-/

@[expose] public section

noncomputable section

namespace Cerny188.Charts

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical

variable {Q A I J : Type*} [Fintype Q] [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {P X Y S U R : Finset Q} {u v w z r p : List A}
    {L B e K M : ℕ} {ρ γ η ε θ D : ℝ} {π : I → ℝ} {W : I → List A}

variable {U V : I → Finset Q}

def bill (δ : A → Q → Q) (U V : I → Finset Q) (w : List A) : ℝ :=
  ∑ i, (lost δ w (U i) + lost δ w (V i))

def moved (δ : A → Q → Q) (U : I → Finset Q) (v : List A) (i : I) : Finset Q :=
  go δ (U i) v

def count (U V : I → Finset Q) : ℝ :=
  ∑ i, (((U i).card : ℝ) + (V i).card)

omit [Fintype Q] in
theorem invoice (δ : A → Q → Q) (U V : I → Finset Q) (u : List A) :
    bill δ U V u = count U V - count (moved δ U u) (moved δ V u) := by
  simp only [bill, lost, count, moved, sum_add_distrib, sum_sub_distrib]
  ring

omit [Fintype I] [Fintype Q] in
theorem moved_moved (δ : A → Q → Q) (U : I → Finset Q) (v w : List A) :
    moved δ (moved δ U v) w = moved δ U (v++w) := by
  ext i x
  simp only [moved,go_append]

theorem joint (nn : 0 ≤ θ)
    (pay : ∀ i, ∀ u : List A, lost δ u (U i) + lost δ u (V i) ≤ D + γ * u.length) :
    ∃ v : List A, (θ - Fintype.card I * γ) * v.length ≤ Fintype.card I * D ∧
      ∀ w : List A, bill δ (moved δ U v) (moved δ V v) w ≤ θ * w.length := by
  obtain ⟨v,h⟩ := cheapest (fun t ↦ (moved δ U t,moved δ V t))
    (fun b ↦ count b.1 b.2) nn
  have p : bill δ U V v ≤ Fintype.card I * (D + γ * v.length) := by
    simpa only [bill, sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ ↦ pay i v)
  rw [invoice] at p
  refine ⟨v,?_,?_⟩
  · have id (F : I → Finset Q) : moved δ F [] = F := funext fun i ↦ go_nil δ (F i)
    have c := h []
    simp only [id,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at c
    linarith only [p,c]
  · intro w
    rw [invoice,moved_moved,moved_moved]
    have c := h (v++w)
    simp only [List.length_append,Nat.cast_add] at c
    linarith only [c]

omit [Fintype Q] in
theorem bill_ge (δ : A → Q → Q) (U V : I → Finset Q) (w : List A) (i : I) :
    lost δ w (U i) + lost δ w (V i) ≤ bill δ U V w :=
  single_le_sum (f:=fun j ↦ lost δ w (U j) + lost δ w (V j))
    (fun _ _ ↦ add_nonneg (lost_nonneg ..) (lost_nonneg ..)) (mem_univ i)

omit [Fintype Q] in
theorem unit {x y : Q} (xU : x ∈ S) (yU : y ∈ S) (ne : x ≠ y)
    (same : run δ w x = run δ w y) : 1 ≤ lost δ w S := by
  have e := lost_insert (notMem_erase x S) (mem_erase.mpr ⟨ne.symm,yU⟩) same
  rw [insert_erase xU] at e
  linarith only [e,lost_nonneg δ w (S.erase x)]

#print axioms joint

end Cerny188.Charts
