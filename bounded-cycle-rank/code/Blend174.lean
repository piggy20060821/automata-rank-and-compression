/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import After174

/-!
# From repeated mixing to a comparison on every physical cut
-/

@[expose] public section

noncomputable section

namespace Cerny174.Events

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q}

/-- Marginal probability of membership in the random set. -/
def hit (π : I → ℝ) (Y : I → Finset Q) (x : Q) := avg π (fun i ↦ ones (Y i) x)

omit [Fintype Q] in
theorem sum_hit (π : I → ℝ) (Y : I → Finset Q) (S : Finset Q) :
    ∑ x ∈ S, hit π Y x = avg π (fun i ↦ ((S ∩ Y i).card : ℝ)) := by
  have h (i : I) : ∑ x ∈ S, ones (Y i) x = ((S ∩ Y i).card : ℝ) := by
    simp [ones]
  simp only [hit,avg,← h,mul_sum]
  rw [sum_comm]

theorem repeat_mix [Nonempty Q] (sc : TransitiveAction δ)
    {f g : Q → ℝ} (z : Gap f g ε) (j : ℕ) :
    Closer δ f g (j * mixingCost (Fintype.card Q)) (ε/4^j) := by
  induction j generalizing f g ε with
  | zero =>
    rw [pow_zero,div_one]
    exact z.hold _ _
  | succ j ih =>
    obtain ⟨I,_,π,W,hp,time,gap⟩ := z.quarter sc
    rw [Nat.succ_mul,Nat.add_comm,pow_succ',← div_div]
    exact (ih gap).lift hp time

/-- The weighted law compares the numbers of origins reaching any test. -/
structure Blend (δ : A → Q → Q) (π : I → ℝ) (W : I → List A) (P X : Finset Q)
    (p : List A) (ρ ε : ℝ) (L : ℕ) : Prop where
  law : Law π
  cost : ∀ i, (W i).length ≤ L
  pos : 0 ≤ ρ
  compare : ∀ S : Finset Q,
    avg π (fun i ↦ ((sources δ P (W i) S).card : ℝ)) ≤
      ρ * avg π (fun i ↦ ((sources δ X (W i) S).card : ℝ)) + ε
  frame : P = out δ p

theorem blend [Nonempty Q] (sc : TransitiveAction δ) (frame : P = out δ p)
    (pos : 0 ≤ ρ) (bal : (P.card : ℝ) = ρ*X.card) (j : ℕ) :
    ∃ (I : Type uQ) (_ : Fintype I) (π : I → ℝ) (W : I → List A),
      Blend δ π W P X p ρ (P.card / (4:ℝ)^j) (j * mixingCost (Fintype.card Q)) := by
  have ini : Gap (ρ • ones X) (ones P) P.card := by
    refine ⟨_,_,smul_nonneg pos (ones_nonneg X),ones_nonneg P,?_,?_,rfl⟩
    · rw [mass_smul,mass_ones,mass_ones,bal]
    rw [mass_smul,mass_ones,bal]
  obtain ⟨I,_,π,W,hp,time,gap⟩ := repeat_mix sc ini j
  refine ⟨I,_,π,W,hp,time,pos,fun S ↦ ?_,frame⟩
  have a := gap.test S
  simp only [mean_smul,Pi.smul_apply,smul_eq_mul,← mul_sum,count_mean] at a
  exact a

/-- A suffix is fixed before the actual cut, with the missed and repeated labels
debited only once. -/
theorem Blend.transport (b : Blend δ π W P X p ρ ε L)
    (keep : ∀ w : List A, w.length ≤ L → P.card ≤ (go δ P (w++p)).card + e)
    (hard : Hard δ X γ) (pos : 0 ≤ γ) (v : List A) (S : Finset Q) :
    ((sources δ P v S).card : ℝ) ≤
      ρ * (∑ x ∈ S, hit π (fun i ↦ go δ X ((W i ++ p) ++ v)) x) +
        (e + ε + ρ * (γ * ((L : ℝ) + p.length + v.length))) := by
  let F := sources δ univ (p++v) S
  let H := sources δ P v S
  have low (i : I) : (H.card : ℝ) ≤ (sources δ P (W i) F).card + (e : ℝ) := by
    have st : go δ P (W i ++ p) ⊆ P := by
      rw [go_append]
      exact (go_sub ..).trans b.frame.ge
    have h := lower_sources st (keep _ (b.cost i)) (show H ⊆ P from filter_subset ..)
    have sub : sources δ P (W i ++ p) H ⊆ sources δ P (W i) F := by
      intro x hx
      obtain ⟨mx,hy⟩ := mem_sources.mp hx
      unfold F
      rw [precomp,← List.append_assoc]
      exact mem_sources.mpr ⟨mx,by rw [run_cat]; exact (mem_sources.mp hy).2⟩
    exact_mod_cast h.trans (Nat.add_le_add_right (card_le_card sub) _)
  have high (i : I) : ((sources δ X (W i) F).card : ℝ) ≤
      (S ∩ go δ X ((W i ++ p) ++ v)).card + γ * ((L : ℝ) + p.length + v.length) := by
    unfold F
    rw [precomp,← List.append_assoc]
    let u := (W i ++ p) ++ v
    let Y := go δ X u
    have t := upper_sources (δ := δ) (X := X) (w := u) (Subset.refl _)
      (show X.card ≤ Y.card + (X.card - Y.card) by omega) S
    have r : ((sources δ X u S).card : ℝ) ≤
        (S ∩ Y).card + ((X.card - Y.card : ℕ) : ℝ) := by exact_mod_cast t
    have h : (u.length : ℝ) ≤ (L : ℝ) + p.length + v.length := by
      have time := b.cost i
      exact_mod_cast (show u.length ≤ L + p.length + v.length by
        simp only [u,List.length_append]; omega)
    rw [Nat.cast_sub (show Y.card ≤ X.card from go_le ..)] at r
    exact r.trans (add_le_add_right
      ((hard u).trans (mul_le_mul_of_nonneg_left h pos)) _)
  have lb := b.law.mono low
  have ub := b.law.mono high
  rw [b.law.constant,avg_add,b.law.constant] at lb
  rw [avg_add,b.law.constant] at ub
  rw [sum_hit]
  unfold H at lb
  linarith only [lb,b.compare F,mul_le_mul_of_nonneg_left ub b.pos]

#print axioms blend
#print axioms Blend.transport

end Cerny174.Events
