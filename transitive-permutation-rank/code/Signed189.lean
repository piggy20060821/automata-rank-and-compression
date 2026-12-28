/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sites189

/-!
# Signed rows survive away from a bounded common exception
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


/-- The union of all supports of silent rows of size at most m on G. -/
def live (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (G : Finset Q) (m : ℕ) :=
  G.filter fun x ↦ ∃ f, silent δ z L [] f ∧ x ∈ bearing f ∧ bearing f ⊆ G ∧
    (bearing f).card ≤ m

omit [DecidableEq A] in
theorem live_sub (δ : A → Q → Q) (z : List A) (L : Finset (List A)) (G : Finset Q)
    (m : ℕ) : live δ z L G m ⊆ G := filter_subset ..

omit [DecidableEq A] in
theorem col_orth : orth (L ×ˢ univ) (col δ z) f ↔ silent δ z L [] f := by
  constructor
  · intro h v hv y
    rw [read_val]
    exact h (v,y) (mem_product.mpr ⟨hv,mem_univ _⟩)
  intro h
  rintro ⟨v,y⟩ hi
  simpa only [read_val,run_nil] using h v (mem_product.mp hi).1 y

omit [DecidableEq A] in
theorem thin.shell (sparse : thin δ z L G q) (sub : E ⊆ G) (m : ℕ) :
    ∃ X : Finset Q, E ⊆ X ∧ X ⊆ G ∧ X.card ≤ (q+1)^(m-1) * E.card ∧
      ∀ f : Q → ℝ, bearing f ⊆ G → silent δ z L [] f → (bearing f).card ≤ m →
      ∀ x ∈ bearing f, x ∉ X →
        ∃ t, silent δ z L [] t ∧ x ∈ bearing t ∧ bearing t ⊆ bearing f \ E := by
  simpa only [col_orth] using narrow.shell sparse sub m

def rate (q e h k c lost : ℕ) := q*e + h*(h+1)^k*c + h*(q*lost+c)

structure Route (δ : A → Q → Q) (z : List A) (L U : Finset (List A))
    (R G E P : Finset Q) : Prop where
  domain : E ⊆ G
  move : ∀ x ∈ G, x ∉ E → ∀ u ∈ U, go δ R u ⊆ R → run δ u x ∈ P
  send : ∀ f, bearing f ⊆ G \ E → silent δ z L [] f → ∀ u ∈ U,
    silent δ z L [] (act δ u f)

theorem route (lib : Library δ z B h k e L) (mv : menu B h U)
    (sz : Cap δ R z ((k+1)*B) q c) (sub : G ⊆ R) (P : Finset Q) :
    ∃ E : Finset Q, E.card ≤ rate q e h k c (R \ P).card ∧ Route δ z L U R G E P := by
  obtain ⟨T,d⟩ := lib.step U mv
  let W (u : List A) := sources δ R u (R \ P)
  let V := visit δ z T R []
  let E := G ∩ (V ∪ U.biUnion W)
  have cap : (U.biUnion W).card ≤ h*(q*(R \ P).card+c) := by
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ mv.1)
    intro u hu
    exact sz.sites ((mv.2 _ hu).trans (by rw [Nat.succ_mul]; omega)) _
  have cost : E.card ≤ rate q e h k c (R \ P).card :=
    (card_le_card inter_subset_right).trans ((card_union_le ..).trans
      (Nat.add_le_add (visits lib mv d sz) cap))
  refine ⟨E,cost,inter_subset_left,?_,?_⟩
  · intro x hx notin u hu back
    by_contra absent
    have xr := sub hx
    exact notin (mem_inter.mpr ⟨hx,mem_union_right _ (mem_biUnion.mpr
      ⟨u,hu,mem_sources.mpr ⟨xr,mem_sdiff.mpr ⟨back (run_mem xr ..),absent⟩⟩⟩)⟩)
  intro f supp quiet u hu
  refine (d.transmit ?_ quiet hu).move
  intro x hx atx
  obtain ⟨xg,ne⟩ := mem_sdiff.mp (supp (mem_bearing.mpr hx))
  exact ne (mem_inter.mpr ⟨xg,mem_union_left _ (mem_filter.mpr ⟨sub xg,atx⟩)⟩)

end Cerny189.Small
