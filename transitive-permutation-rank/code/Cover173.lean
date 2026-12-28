/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Excess173

/-!
# Using fractional covers with actual words
-/

@[expose] public section

noncomputable section

namespace Cerny173

open Finset Cerny104 Cerny105 Cerny110 Cerny114 Cerny171
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {U V P C X Y Z : Finset Q} {W : Finset (Finset Q)} {F : Q → Finset Q}
    {f g : Q → ℝ} {a b c h m q ε θ σ ρ η ξ τ G R : ℝ}
    {x y z : Q} {p u v w : List A}
    {r d n k s t j H L B J K D T N M l i e : ℕ}

variable {I : Type*} [Fintype I] {π : I → ℝ} {S : I → Finset Q} {W₁ : I → List A}

def Covers (S : I → Finset Q) (π : I → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∀ x, 1 ≤ ∑ i, if x ∈ S i then π i else 0

def bundle (δ : A → Q → Q) (c : ℝ) (π : I → ℝ) (S : I → Finset Q) (W : I → List A) :=
  ∑ i, π i * ((W i).length + c * #(go δ (S i) (W i)))

theorem cover_sum (C : Covers S π) (hn : ∀ x, 0 ≤ f x) :
    ∑ x, f x ≤ ∑ i, π i * ∑ x ∈ S i, f x := by
  calc
    _ ≤ ∑ x, (∑ i, if x ∈ S i then π i else 0) * f x :=
      sum_le_sum fun x _ ↦ le_mul_of_one_le_left (hn _) (C.2 x)
    _ = ∑ x, ∑ i, if x ∈ S i then π i * f x else 0 := by
      simp only [sum_mul,ite_mul,zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_ite_mem univ (S i) (fun x ↦ π i * f x),univ_inter,mul_sum]

theorem cover_upper (C : Covers S π) (δ : A → Q → Q)
    (c : ℝ) (W : I → List A) (r : ℕ) :
    Upper δ r c (bundle δ c π S W - c*r) := by
  intro f hf
  rw [sub_add_cancel]
  exact (cover_sum C hf.1).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (hf.2 _ _) (C.1 i))

theorem cover_price (C : Covers S π) (hc : 0 ≤ c) (δ : A → Q → Q)
    (W : I → List A) (r : ℕ) :
    price δ r c ≤ bundle δ c π S W - c*r :=
  price_le (cover_upper C δ c W r) hc

theorem cover_to_word (C : Covers S π) (W : I → List A) (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c) :
    ∃ w, #(out δ w) = #(out δ v) ∧
      (w.length : ℝ) ≤ bill (pairs (Fintype.card Q))
       (bundle δ c π S W - c * #(out δ v)) (Fintype.card Q - #(out δ v)) :=
  round_full (cover_upper C δ c W _) hv hc

#print axioms cover_to_word

end Cerny173
