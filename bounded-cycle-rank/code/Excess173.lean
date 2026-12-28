/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Square173

/-!
# The single-price invariant and its relation to a shortest minimum-rank word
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

def values (δ : A → Q → Q) (c : ℝ) : Set ℝ :=
  {s | ∃ f, PriceRow δ c f ∧ (∑ x, f x) = s}

def price (δ : A → Q → Q) (r : ℕ) (c : ℝ) : ℝ :=
  sSup (values δ c) - c * r

omit [Fintype Q] in
theorem zero_row (δ : A → Q → Q) (hc : 0 ≤ c) :
    PriceRow δ c (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ le_rfl, fun U w ↦ ?_⟩
  rw [sum_const_zero]
  positivity

theorem price_upper (δ : A → Q → Q) (r : ℕ) (c : ℝ) :
    Upper δ r c (price δ r c) := by
  have bd : BddAbove (values δ c) := by
    refine ⟨([] : List A).length + c * #(out δ [] : Finset Q),?_⟩
    intro x hx
    obtain ⟨f,hf,rfl⟩ := hx
    exact upper_of_word δ c [] f hf
  intro f hf
  unfold price
  rw [sub_add_cancel]
  exact le_csSup bd ⟨_,hf,rfl⟩

theorem price_le (hu : Upper δ r c G) (hc : 0 ≤ c) :
    price δ r c ≤ G := by
  apply sub_le_iff_le_add.mpr
  apply csSup_le (show (values δ c).Nonempty from ⟨_,_,zero_row δ hc,rfl⟩)
  rintro s ⟨f,hf,rfl⟩
  exact hu f hf

theorem price_note (hv : Bottom δ v) (hc : 0 ≤ c) :
    0 ≤ price δ #(out δ v) c ∧ price δ #(out δ v) c ≤ v.length :=
  ⟨upper_nonneg (price_upper δ _ c) hv hc,price_le (upper_of_word δ c v) hc⟩

theorem price_compare (hv : Bottom δ v)
    (hc : (pairs (Fintype.card Q) : ℝ) ≤ c)
    (hs : ∀ w, #(out δ w) = #(out δ v) → v.length ≤ w.length) :
    let n := Fintype.card Q
    let r := #(out δ v)
    let Z := price δ r c
    0 ≤ Z ∧ Z ≤ v.length ∧ (v.length : ℝ) ≤ bill (pairs n) Z (n-r) ∧
      (v.length:ℝ)^2 ≤ (n:ℝ)^3 * Z := by
  let hn := (Nat.cast_nonneg _).trans hc
  obtain ⟨w,hw,h⟩ := round_full (price_upper δ _ c) hv hc
  obtain ⟨u,hu,he⟩ := transfer (price_upper δ _ c) hv hc
  exact ⟨(price_note hv hn).1,(price_note hv hn).2,
    (Nat.cast_le.mpr (hs _ hw)).trans h,
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hs _ hu)) 2).trans he⟩

#print axioms price_compare

end Cerny173
