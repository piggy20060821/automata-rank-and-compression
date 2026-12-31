/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinMatter180

/-!
# Each two-step movement either raises the tracked atom or pays in actual rank
-/

@[expose] public section

noncomputable section

namespace Cerny180.Twin

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny179.Priced
variable {a q : Q} {Y₀ : Finset Q} {z₀ : List A} {τ γ α R J W : ℝ} {l M₀ r₀ k : ℕ}

def altitude (δ : A → Q → Q) (p : List A) (X J : ℝ) :=
  J*X - 4*(out δ p).card

def carries (δ : A → Q → Q) (f : Q → ℝ) (p : List A) (X : ℝ) :=
  ∃ z, X ≤ act δ p f z

def Flight (δ : A → Q → Q) (f : Q → ℝ) (L : ℕ) (β e J : ℝ) :=
  ∀ p : List A, p.length + 2*Fintype.card Q ≤ L →
  ∀ X ≥ β, carries δ f p X →
    ∃ (w : List A) (Z : ℝ), w.length ≤ p.length + 2*Fintype.card Q ∧ β ≤ Z ∧
    carries δ f w Z ∧
    β ≤ (6+altitude δ w Z J-altitude δ p X J)*e

theorem Deleted.flight (lost : Deleted δ b v y i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (pb : 0 < β) (pe : 0 ≤ e) (jump : β ≤ J*e*e)
    (quiet : ∀ u : List A, u.length ≤ L → ∀ t : List A, t.length ≤ Fintype.card Q →
      |reading (act δ u f) (tap (δ b) (atCut δ (t++v) y) 0)| ≤ e) :
    Flight δ f L β e J := by
  rintro p lp X high ⟨z,hz⟩
  obtain ⟨r,lr,hit⟩ := sc.short z i
  let u := p++r
  let w := u++sweep δ b
  have price : w.length ≤ p.length + 2*Fintype.card Q := by
    simp only [w,u,List.length_append,sweep,List.length_replicate]
    omega
  have lu : u.length ≤ L := by
    simp only [u,List.length_append]
    omega
  have mass : X ≤ act δ u f i := by
    unfold u
    rw [act_cat]
    exact hz.trans (push_atom (act_nonneg δ p nn) hit)
  have rank : ((out δ u).card:ℝ) ≤ (out δ p).card := by
    rw [show u = p++r from rfl,out_append]
    exact Nat.cast_le.mpr (go_le ..)
  have rank' : ((out δ w).card:ℝ) ≤ (out δ u).card := by
    rw [show w = u++sweep δ b from rfl,out_append δ u (sweep δ b)]
    exact Nat.cast_le.mpr (go_le ..)
  have flow : act δ w f = act δ (sweep δ b) (act δ u f) := act_cat ..
  by_cases low : ∀ q, act δ w f q ≤ X+e
  · refine ⟨w,X,price,high,?_,?_⟩
    · refine ⟨run δ (sweep δ b) i,?_⟩
      rw [flow]
      exact mass.trans (push_atom (act_nonneg δ u nn) rfl)
    have a : Routed δ b v y i (act δ u f) X e :=
      ⟨act_nonneg δ u nn,pb.trans_le high,pe,mass,by rwa [← flow],quiet u lu⟩
    have bound := a.drop lost (S:=out δ u) (by
      intro q hq
      rw [act_apply]
      exact sum_eq_zero fun z hz ↦ ite_eq_right (fun eq ↦ hq (mem_go.mpr ⟨z,hz,eq⟩)))
    apply (high.trans bound).trans
    apply mul_le_mul_of_nonneg_right _ pe
    unfold altitude
    rw [show w = u++sweep δ b from rfl,out_append δ u (sweep δ b)]
    linarith only [rank]
  push Not at low
  obtain ⟨q,more⟩ := low
  refine ⟨w,X+e,price,high.trans (le_add_of_nonneg_right pe),⟨q,more.le⟩,?_⟩
  apply jump.trans
  apply mul_le_mul_of_nonneg_right _ pe
  unfold altitude
  linarith only [rank,rank']

#print axioms Deleted.flight

end Cerny180.Twin
