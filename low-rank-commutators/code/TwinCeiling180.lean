/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinForecast180

/-!
# An actual trajectory cannot pay the same macroscopic bill on arbitrarily many scales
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

theorem Climb.impossible (h : Climb δ f r₀ β C J)
    (mf : β*Fintype.card Q ≤ mass f) (pr : 0 < r₀)
    (pn : 2^k*r₀ ≤ Fintype.card Q) (pc : 0 ≤ C) (pb : 0 ≤ β)
    (pj : 0 ≤ J) (cost : 11*C < k*β) (fee : J*W ≤ Fintype.card Q)
    (high : ∀ w : List A, w.length ≤ 2*Fintype.card Q*Fintype.card Q →
      ∀ z, act δ w f z ≤ W) : False := by
  obtain ⟨w,Z,lw,_,⟨z,hz⟩,paid⟩ := h.stages mf pr pn
  have len : w.length ≤ 2*Fintype.card Q*Fintype.card Q :=
    lw.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pn))
  have hz' := (mul_le_mul_of_nonneg_left (hz.trans (high w len z)) pj).trans fee
  have total : ((out δ []).card:ℝ) ≤ Fintype.card Q := Nat.cast_le.mpr (card_le_univ _)
  have low : 0 ≤ ((out δ w).card:ℝ) := Nat.cast_nonneg _
  have n' : (2:ℝ)^k*r₀ ≤ Fintype.card Q := by exact_mod_cast pn
  have bound : 6*((2:ℝ)^k*r₀-r₀)+altitude δ w Z J-altitude δ [] β J ≤
      11*(Fintype.card Q:ℝ) := by
    unfold altitude
    linarith only [hz',low,total,n',Nat.cast_nonneg (α:=ℝ) r₀,mul_nonneg pj pb]
  have pos : 0 < (Fintype.card Q:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  linarith only [paid,mul_le_mul_of_nonneg_left bound pc,mul_lt_mul_of_pos_right cost pos]

def ratio (k : ℕ) : ℝ := 1/2^k

theorem ratio_pos (k : ℕ) : 0 < ratio k := by unfold ratio; positivity

theorem ratio_one (k : ℕ) : ratio k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem grid (large : 2^k*(2*K+4) ≤ n) :
    ∃ r : ℕ, 2*K+4 ≤ r ∧ 2^k*r ≤ n ∧ ratio k*n ≤ 2*r := by
  have pp : 0 < (2:ℕ)^k := by positivity
  let r := n/2^k
  have rm : 2*K+4 ≤ r := (Nat.le_div_iff_mul_le pp).mpr (by rwa [Nat.mul_comm])
  have rn : 2^k*r ≤ n := Nat.mul_div_le n _
  refine ⟨r,rm,rn,?_⟩
  have q : n < 2^k*(r+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have a : n % 2^k + 2^k*r = n := Nat.mod_add_div n _
    have b := Nat.mod_lt n pp
    omega
  have le : n ≤ 2^k*(2*r) :=
    q.le.trans <| Nat.mul_le_mul_left _ (by omega)
  unfold ratio
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast le

theorem Curve.impossible (h : Curve δ f v y R (ratio k)) (freq : Frequencies δ b K v y)
    (lost : Deleted δ b v y i j) (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (pr : 1 ≤ R) (pb : 0 < β) (cap : β ≤ 1) (mf : β*Fintype.card Q ≤ mass f)
    (live : y ∈ out δ v) (cheap : act δ v f y ≤ W)
    (large : 2^k*(2*K+4) ≤ Fintype.card Q) (cost : 11*toll K R < k*β)
    (fee : (2/ratio k)^2*(W+16*R) ≤ Fintype.card Q) : False := by
  have np : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨r,rm,rn,sm⟩ := grid large
  have flight := h.climb freq lost sc nn pr (ratio_pos k) pb cap np sm rm
  apply flight.impossible mf (by omega) rn (zero_le_one.trans (toll_one pr _))
    pb.le (sq_nonneg _) cost fee
  intro w lw z
  exact (h.high pr (ratio_pos k) (ratio_one k) sc nn live lw z).trans
    (add_le_add_left cheap _)

#print axioms Climb.impossible
#print axioms Curve.impossible

end Cerny180.Twin
