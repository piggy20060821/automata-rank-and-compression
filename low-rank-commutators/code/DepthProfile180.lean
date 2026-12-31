/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import DepthBill180

/-!
# A common raw mean profile at all prices
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet Cerny179.Priced
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}

namespace Deep

theorem price_budget (gp : 0 < γ) (lp : 0 < L) (np : 0 < n) (tp : 0 < τ)
    (pay : 256*L*e ≤ n*τ) :
    let k := 64*L*γ/n
    let s := 16*k/τ
    4*L*(2*γ+4*γ+2*s*e) ≤ n*k := by
  intro k s
  have kn : n*k = 64*L*γ := mul_div_cancel₀ _ np.ne'
  have st : s*τ = 16*k := div_mul_cancel₀ _ tp.ne'
  have sl : 0 ≤ s := by unfold s k; positivity
  have h := mul_le_mul_of_nonneg_left pay sl
  have ht : s*(n*τ) = 16*(64*L*γ) := by
    rw [mul_left_comm,st,mul_left_comm,kn]
  linarith only [h,ht,kn,mul_pos lp gp]

theorem retained (w z p : List A) (δ : A → Q → Q) (β ε τ : ℝ) (f g : Q → ℝ)
    {l : ℕ} (tl : τ ≤ 1)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card))
    (bad : 4*l*((out δ p).filter (Fails δ β ε τ f g (w++p))).card ≤ Fintype.card Q) :
    ∃ Y : Finset Q, Fintype.card Q ≤ 4*l*Y.card ∧
    ∀ y ∈ Y, y ∈ out δ (w++p) ∧ y ∉ out δ (z++(w++p)) ∧
      ∀ u, (act δ (u++(w++p)) f y-act δ (w++p) f y)^2 ≤ ε^2*price2 β (lengthCost u) := by
  let P := out δ p
  let U := P.filter (Fails δ β ε τ f g (w++p))
  let R := out δ (z++(w++p))
  let Y := P \ (U ∪ R)
  have incl : P ⊆ Y ∪ (U ∪ R) := by
    intro x hx
    by_cases h : x ∈ U ∪ R
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have cnt : P.card ≤ Y.card + (U.card+(out δ z).card) := by
    have r : R.card ≤ (out δ z).card := by
      unfold R out
      rw [go_append]
      exact card_image_le
    exact (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left r _)) _))
  refine ⟨Y,?_,?_⟩
  · have t : (out δ p).card-(out δ z).card ≤ Y.card+U.card := by
      change P.card - _ ≤ _
      omega
    have b := gap.trans (Nat.mul_le_mul_left _ t)
    change 4*l*U.card ≤ _ at bad
    rw [Nat.mul_add] at b
    nlinarith only [b,bad]
  intro y hy
  obtain ⟨hY,hu⟩ := mem_sdiff.mp hy
  have f0 : ¬ Fails δ β ε τ f g (w++p) y :=
    fun h ↦ hu (mem_union_left _ (mem_filter.mpr ⟨hY,h⟩))
  have x := not_or.mp f0
  refine ⟨?_,fun h ↦ hu (mem_union_right _ h),fun u ↦ (lt_of_not_ge ?_).le⟩
  · by_contra e
    have zz : act δ (w++p) g y = 0 := by
      rw [act_apply]
      exact sum_eq_zero fun t ht ↦ ite_eq_right fun he ↦ e (mem_go.mpr ⟨t,ht,he⟩)
    apply x.1
    rw [error,zz,zero_sub,abs_neg,abs_one]
    linarith
  exact fun h ↦ x.2 ⟨u,h⟩

/-- No connectivity, alphabet size or synchronizability assumption.
Every insertion is priced using its true length, including beyond the square-root regime. -/
theorem profile {l : ℕ} (lp : 1 ≤ l) (np : 0 < Fintype.card Q)
    (gp : 0 < γ) (tp : 0 < τ) (tl : τ ≤ 1)
    (guard : ∀ w : List A, ((out δ p).card:ℝ) ≤ (go δ (out δ p) w).card + e + γ*w.length)
    (pay : 256*(l:ℝ)*(e+γ*p.length) ≤ Fintype.card Q*τ)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card)) :
    ∃ (f : Q → ℝ) (v : List A) (Y : Finset Q), 0 ≤ f ∧
      (1/(2*l:ℝ))*Fintype.card Q ≤ mass f ∧ mass f ≤ Fintype.card Q ∧
      Fintype.card Q ≤ 4*l*Y.card ∧ ∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v) ∧
      ∀ u, (act δ (u++v) f y-act δ v f y)^2 ≤
        (512*(l:ℝ)*γ*τ)*lengthCost u*(1+(512*(l:ℝ)*γ/τ)*lengthCost u) := by
  let N := Fintype.card Q
  have rp : 0 < (N:ℝ) := Nat.cast_pos.mpr np
  have lp' : 0 < (l:ℝ) := by exact_mod_cast lp
  let ε := Real.sqrt (512*(l:ℝ)*γ*τ)
  let β := 512*(l:ℝ)*γ/τ
  let k := 64*(l:ℝ)*γ/(N:ℝ)
  let s := 16*k/τ
  have ep : 0 < ε := by unfold ε; positivity
  have esq : ε^2 = 512*(l:ℝ)*γ*τ := Real.sq_sqrt (by positivity)
  have bl : 0 ≤ β := by unfold β; positivity
  have kp : 0 < k := by unfold k; positivity
  have sl : 0 ≤ s := by unfold s; positivity
  have small : ε^2 ≤ τ^2 * β := by
    rw [esq]
    unfold β
    apply le_of_eq
    field_simp
  have floor : 16*k ≤ s*τ := (div_mul_cancel₀ _ tp.ne').symm.le
  have bill : 8*(N:ℝ)*τ*k ≤ ε^2 := by
    have kn : (N:ℝ)*k = 64*(l:ℝ)*γ := mul_div_cancel₀ _ rp.ne'
    rw [esq]
    linarith only [congrArg (τ * ·) kn]
  obtain ⟨f,g,w,nn,mf,_,_,size⟩ := all_bills guard rp tp sl gp.le ep bl small floor bill gp
  let U := (out δ p).filter (Fails δ β ε τ f g (w++p))
  have bad : 4*l*U.card ≤ N := by
    have h : 4*(l:ℝ)*U.card ≤ (N:ℝ) := by
      apply le_of_mul_le_mul_right _ kp
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left size (show 0 ≤ 4*(l:ℝ) by positivity)).trans
        (price_budget gp lp' rp tp pay)
    exact_mod_cast h
  obtain ⟨Y,cy,prop⟩ := retained w z p δ β ε τ f g tl gap bad
  have cap : N ≤ 2*l*(out δ p).card :=
    gap.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  refine ⟨f,w++p,Y,nn,?_,by rw [mf]; exact_mod_cast (card_le_univ (out δ p)),cy,?_⟩
  · rw [mf,one_div,inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast cap
  intro y hy
  obtain ⟨inV,outV,acc⟩ := prop y hy
  refine ⟨inV,outV,?_⟩
  intro u
  have h := acc u
  rw [esq,price2,mult,← mul_assoc] at h
  exact h

/-- The shorter range recovers the familiar accuracy format, with the longer range retained. -/
theorem profile_at {l : ℕ} (lp : 1 ≤ l) (np : 0 < Fintype.card Q)
    (gp : 0 < γ) (tp : 0 < τ) (tl : τ ≤ 1)
    (guard : ∀ w : List A, ((out δ p).card:ℝ) ≤ (go δ (out δ p) w).card + e + γ*w.length)
    (pay : 256*(l:ℝ)*(e+γ*p.length) ≤ Fintype.card Q*τ)
    (gap : Fintype.card Q ≤ 2*l*((out δ p).card-(out δ z).card))
    (T : ℝ) (cap : 512*(l:ℝ)*γ*T ≤ τ) :
    ∃ (f : Q → ℝ) (v : List A) (Y : Finset Q), 0 ≤ f ∧
      (1/(2*l:ℝ))*Fintype.card Q ≤ mass f ∧ mass f ≤ Fintype.card Q ∧
      Fintype.card Q ≤ 4*l*Y.card ∧ ∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v) ∧
      Accurate δ v y f T (Real.sqrt (1024*(l:ℝ)*γ*τ)) ∧
      ∀ u, (act δ (u++v) f y-act δ v f y)^2 ≤
        (512*(l:ℝ)*γ*τ)*lengthCost u*(1+(512*(l:ℝ)*γ/τ)*lengthCost u) := by
  obtain ⟨f,v,Y,nn,lo,hi,cy,prop⟩ := profile lp np gp tp tl guard pay gap
  refine ⟨f,v,Y,nn,lo,hi,cy,?_⟩
  intro y hy
  obtain ⟨inV,outV,acc⟩ := prop y hy
  refine ⟨inV,outV,?_,acc⟩
  intro u hu
  have fac : 512*(l:ℝ)*γ/τ*lengthCost u ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_one tp).mpr
      ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 512*(l:ℝ)*γ)).trans cap)
  rw [Real.sq_sqrt (by positivity)]
  apply (acc u).trans
  have c := lc_pos u
  exact (mul_le_mul_of_nonneg_left (add_le_add_right fac (1:ℝ))
    (show 0 ≤ 512*(l:ℝ)*γ*τ*lengthCost u by positivity)).trans (by apply le_of_eq; ring)

#print axioms profile
#print axioms profile_at

end Deep

end Cerny180
