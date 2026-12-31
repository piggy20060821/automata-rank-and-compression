/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import HingeTotal180
public import HingeNumbers180

/-!
# The price of an arbitrary list of true operations detecting every disappearance
-/

@[expose] public section

noncomputable section

namespace Cerny180.Thin

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open Cerny179.Mark
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x b r g₀ a κ s B D E M V γ ε τ ρ : ℝ} {j n l m H k d K L : ℕ}

theorem exclude (lp : 1 ≤ l) (dp : 1 ≤ d) (kp : 1 ≤ K) (np : 0 < Fintype.card Q)
    (gp : 0 < γ) (guard : Hard δ (out δ p) γ)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card))
    (time : 1024*(l:ℝ)^2*d*K*γ*(p.length+L+1) ≤ Fintype.card Q)
    (fee : 1024*(l:ℝ)^2*d*K^2*γ*(L+1) ≤ 1)
    (atk : Attack δ z L d K) : False := by
  let P := out δ p
  let n := (Fintype.card Q:ℝ)
  let τ := 1/(8*(l:ℝ)*d*K)
  have l₁ : 1 ≤ (l:ℝ) := by exact_mod_cast lp
  have d₁ : 1 ≤ (d:ℝ) := by exact_mod_cast dp
  have k₁ : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  have n₁ : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card Q from np)
  have pl := zero_lt_one.trans_le l₁
  have pd := zero_lt_one.trans_le d₁
  have pk := zero_lt_one.trans_le k₁
  have tp : 0 < τ := by unfold τ; positivity
  have tl : τ ≤ 1 := by
    apply div_le_self zero_le_one
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) l₁) d₁) k₁
  have ord : (out δ z).card ≤ P.card := by
    by_contra! bad
    have t : (out δ p).card - (out δ z).card = 0 := Nat.sub_eq_zero_of_le bad.le
    rw [t,mul_zero] at gap
    omega
  have rank : n ≤ 2*(l:ℝ)*((P.card:ℝ)-(out δ z).card) := by
    rw [← Nat.cast_sub ord]
    unfold n P
    exact_mod_cast gap
  obtain ⟨heavy,final⟩ := arithmetic gp l₁ d₁ k₁ n₁ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rank time fee
  obtain ⟨μ,B,h,cp,bn,pay,sel⟩ := choose guard rfl gp tp.le
  have big : ∃ x, 1/(4*(l:ℝ)) < held δ P μ x := by
    by_contra! low
    have t : mass (held δ P μ) ≤ n*(1/(4*(l:ℝ))) := by
      have u := sum_le_sum (s:=univ) fun x _ ↦ low x
      rwa [sum_const,nsmul_eq_mul,card_univ] at u
    have k : (P.card:ℝ) ≤ mass (held δ P μ) + γ*cost μ := paid_mass guard h
    exact not_lt_of_ge (k.trans (add_le_add t (mul_le_mul_of_nonneg_left cp gp.le))) heavy
  obtain ⟨x,hx⟩ := big
  obtain ⟨W,size,lim,det⟩ := atk P μ h x (lt_trans (by positivity) hx)
  let S := insert ([] : List A) W
  have ne : S.Nonempty := insert_nonempty ..
  have len : ∀ a ∈ S, a.length ≤ L := by
    intro a ha
    rcases mem_insert.mp ha with rfl|m
    · exact Nat.zero_le _
    exact lim _ m
  have tot : (S.card:ℝ) ≤ K*n+1 := by
    have c := (card_insert_le [] W).trans (Nat.add_le_add_right size 1)
    unfold n S
    exact_mod_cast c
  have use : ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
      ∃ a ∈ S, 2*τ ≤ misses δ P (post μ a) v y := by
    intro v y hit lost
    obtain ⟨a,m,t⟩ := det v y hit lost
    refine ⟨a,mem_insert_of_mem m,?_⟩
    apply le_of_mul_le_mul_left _ (mul_pos pd pk)
    have eq : (d:ℝ)*K*(2*τ) = 1/(4*(l:ℝ)) := by unfold τ; field_simp; ring
    rw [eq]
    exact hx.le.trans t
  obtain ⟨w,hi⟩ := sel _ (blend_prob h ne)
  have first := finish_cost guard rfl h gp tp.le cp bn ne len hi
  have second := spread_total h ne len gp pay hi
  have lower := all_charged h ne tp tl use (w++p)
  exact not_lt_of_ge (lower.trans (add_le_add first
    (second.trans (mul_le_mul_of_nonneg_right tot (by positivity))))) final

#print axioms exclude

end Cerny180.Thin
