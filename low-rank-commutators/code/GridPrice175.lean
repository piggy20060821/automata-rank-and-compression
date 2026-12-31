/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GridRow175

/-!
# Testing the common score on all continuations and on the physical indicator
-/

@[expose] public section

noncomputable section

namespace Cerny175.Grid

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X : Finset Q} {y : Q} {p u v w z : List A} {S : Finset (List A)} {k : ℕ}
    {τ t x b L d γ : ℝ} {f g : Q → ℝ}

/-- The real bound L holds simultaneously for every physical middle word. -/
def Pays (δ : A → Q → Q) (P : Finset Q) (p : List A) (τ γ : ℝ) (g : Q → ℝ) (L : ℝ) :=
  ∀ w : List A, loss δ P τ g (w++p) ≤ L + 4*γ*w.length

/-- Loss from the actual indicator is at most twice the number of missed outputs. -/
theorem indicator (hp : 0 < τ) (stay : go δ P w ⊆ P) :
    loss δ P τ (ones P) w ≤ 2*((P.card:ℝ)-(go δ P w).card) := by
  have point (y : Q) :
      huber τ (error δ w (ones P) y) ≤
        act δ w (ones P) y + 1 - 2 * ones (go δ P w) y := by
    apply le_trans (huber_le hp _)
    have h := count_sources δ P {y} w
    rw [sum_singleton] at h
    by_cases yy : y ∈ go δ P w
    · obtain ⟨x,m,e⟩ := mem_go.mp yy
      have c : 0 < (sources δ P w {y}).card :=
        card_pos.mpr ⟨x,mem_sources.mpr ⟨m,mem_singleton.mpr e⟩⟩
      have a : 1 ≤ act δ w (ones P) y := by
        rw [h]
        exact_mod_cast (show 1 ≤ (sources δ P w {y}).card by omega)
      rw [error,abs_of_nonneg (sub_nonneg.mpr a),ones,ite_eq_left yy]
      linarith
    rw [error,ones,ite_eq_right yy]
    have p : 0 ≤ act δ w (ones P) y := act_nonneg _ _ (ones_nonneg P) _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have k := sum_le_sum (s := P) fun y _ ↦ point y
  have h : sources δ P w P = P := filter_true_of_mem fun x m ↦ stay (run_mem m ..)
  have b : ∑ y ∈ P, ones (go δ P w) y = ((go δ P w).card:ℝ) := by
    simp [ones,inter_eq_right.mpr stay]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,b,sum_const,nsmul_eq_mul,
    count_sources,h] at k
  unfold loss
  linarith only [k]

/-- The least payment for a fixed real row is attained by a genuine word. -/
theorem best (δ : A → Q → Q) (P : Finset Q) (p : List A) (τ : ℝ)
    (h : 0 ≤ γ) (g : Q → ℝ) :
    ∃ L, Pays δ P p τ γ g L ∧ ∃ w,
      loss δ P τ g (w++p) = L + 4*γ*w.length := by
  let Z (u : Q → Q) := ∑ y ∈ P, huber τ (act δ p (move u g) y - 1)
  obtain ⟨w,hw⟩ := Cerny174.Events.cheapest (run δ) (fun u ↦ -Z u)
    (show 0 ≤ 4*γ by positivity)
  have eq (u : List A) : Z (run δ u) = loss δ P τ g (u++p) := by
    simp only [loss,error,act_cat]
    rfl
  refine ⟨loss δ P τ g (w++p) - 4*γ*w.length,fun v ↦ ?_,w,by ring⟩
  have a := hw v
  rw [eq w,eq v] at a
  linarith only [a]

theorem Pays.pos (a : Pays δ P p τ γ g L) (hp : 0 < τ) : 0 ≤ L := by
  simpa using (loss_pos δ P hp g _).trans (a [])

theorem Pays.bill (a : Pays δ P p τ γ g L) (S : Finset (List A)) (w : List A) :
    (∑ v ∈ S, loss δ P τ g (v++(w++p))) ≤
      S.card*(L + 4*γ*w.length) + 4*γ*↑(∑ v ∈ S, v.length) := by
  have h (v : List A) : loss δ P τ g (v++(w++p)) ≤
      L + 4*γ*w.length + 4*γ*v.length := by
    have b := a (v++w)
    rw [List.append_assoc,List.length_append,Nat.cast_add] at b
    linarith only [b]
  have k := sum_le_sum (s := S) fun v _ ↦ h v
  rwa [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at k

#print axioms best
#print axioms indicator

end Cerny175.Grid
