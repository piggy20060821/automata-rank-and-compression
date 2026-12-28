/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cancel149

/-!
# Simultaneous control of all target sets by a common distribution
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X S F : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ}
    {I U : Type*} [Fintype I] [Fintype U] {p : I → ℝ} {q : U → ℝ}
    {W : I → List A} {V : U → List A}

/-- All tests are checked after one choice of the finite law. -/
def Spread (δ : A → Q → Q) (h : Q → ℝ) (L : ℕ) (ε : ℝ) : Prop :=
  ∃ (I : Type uQ) (_ : Fintype I) (p : I → ℝ) (W : I → List A),
    Law p ∧ (∀ i, (W i).length ≤ L) ∧ ∀ S : Finset Q, ∑ x ∈ S, mean δ p W h x ≤ ε

theorem spread_small (hf : 0 ≤ f) (hg : 0 ≤ g) (small : mass g ≤ ε) :
    Spread δ (g-f) L ε := by
  refine ⟨Option Q,inferInstance,point none,fun _ ↦ [],point_law none,fun _ ↦ by simp,?_⟩
  intro S
  have a (x : Q) : mean δ (point (none : Option Q)) (fun _ ↦ []) (g-f) x = g x - f x := by
    simp only [mean,act_nil,Pi.sub_apply,(point_law (none : Option Q)).constant]
  refine le_trans (sum_le_sum (g:=g) fun x _ ↦ (a x).le.trans (sub_le_self _ (hf x))) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ ↦ hg y).trans small

theorem spread_add {I : Type uQ} [Fintype I] {p : I → ℝ} {W : I → List A}
    (hp : Law p) (cost : ∀ i, (W i).length ≤ k)
    (tail : Spread δ (mean δ p W h) L ε) : Spread δ h (k+L) ε := by
  obtain ⟨U,ι,q,V,hq,a,c⟩ := tail
  refine ⟨I×U,inferInstance,product p q,fun i ↦ W i.1 ++ V i.2,product_law hp hq,?_,?_⟩
  · intro i
    rw [List.length_append]
    exact Nat.add_le_add (cost _) (a _)
  intro S
  rw [mean_concat]
  exact c S

theorem cancel_block [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : 0 < d)
    (gap : (Fintype.card Q:ℝ)*d ≤ mass f - mass g)
    (large : d ≤ mass g) :
    ∃ (W : Option Q → List A) (f' g' : Q → ℝ),
      (∀ i, (W i).length ≤ Fintype.card Q - 1) ∧
      0 ≤ f' ∧ 0 ≤ g' ∧ mass f' - mass g' = mass f - mass g ∧
      mass g' + d/2 ≤ mass g ∧ g' - f' = mean δ (weights d g) W (g-f) := by
  obtain ⟨x,rich⟩ := rich_source hg gap
  choose V cost reach using fun y ↦ sc.short x y
  let W : Option Q → List A := fun i ↦ i.elim [] V
  let r := weights d g none • g
  have p := weights_law hd hg
  refine ⟨W,mean δ (weights d g) W f - r,mean δ (weights d g) W g - r,?_,
    sub_nonneg.mpr (supply hd hf hg rich reach),sub_nonneg.mpr (held hd hg rfl),?_,?_,?_⟩
  · rintro (_|y)
    · exact Nat.zero_le _
    exact cost y
  · rw [mass_sub,mass_sub,mean_mass p,mean_mass p]
    ring
  · rw [mass_sub,mean_mass p]
    linarith [show d/2 ≤ mass r from gain hd large]
  rw [mean_sub,sub_sub_sub_cancel_right]

/-- With gap at least n*d, the remaining demand decreases by at least d/2
per block of n-1 original letters, until it is at most ε. -/
theorem mixing [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hd : 0 < d) (small : d ≤ ε)
    (gap : (Fintype.card Q:ℝ)*d ≤ mass f - mass g)
    (steps : mass g ≤ ε + k*(d/2)) :
    Spread δ (g-f) (k*(Fintype.card Q-1)) ε := by
  induction k generalizing f g with
  | zero =>
    apply spread_small hf hg
    simpa using steps
  | succ k ih =>
    by_cases a : mass g ≤ ε
    · exact spread_small hf hg a
    obtain ⟨W,f',g',time,b,c,e,drop,eq⟩ := cancel_block sc hf hg hd gap
      (small.trans (le_of_not_ge a))
    have few : mass g' ≤ ε + k*(d/2) := by
      rw [Nat.cast_succ,add_mul,one_mul] at steps
      linarith
    have h := ih b c (gap.trans e.ge) few
    rw [eq] at h
    rw [Nat.succ_mul,Nat.add_comm]
    exact spread_add (weights_law hd hg) time h

#print axioms mixing

end Cerny149
