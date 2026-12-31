/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinFlight180

/-!
# One scale of the real trajectory and summation over successive doublings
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

theorem Flight.iter (a : Flight δ f L β e J)
    (room : p.length+m*(2*Fintype.card Q) ≤ L)
    (high : β ≤ X) (start : carries δ f p X) :
    ∃ (w : List A) (Z : ℝ), w.length ≤ p.length + m*(2*Fintype.card Q) ∧
    β ≤ Z ∧ carries δ f w Z ∧
    m*β ≤ (6*m+altitude δ w Z J-altitude δ p X J)*e := by
  induction m with
  | zero => exact ⟨p,X,by simp,high,start,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨u,R,lu,hq,hc,charged⟩ := ih (by omega)
    obtain ⟨w,Z,lw,hz,put,bill⟩ := a u (by omega) R hq hc
    refine ⟨w,Z,by omega,hz,put,?_⟩
    rw [Nat.cast_succ]
    linarith only [charged,bill]

def Climb (δ : A → Q → Q) (f : Q → ℝ) (r : ℕ) (β C J : ℝ) :=
  ∀ m : ℕ, r ≤ m → m ≤ Fintype.card Q →
    Flight δ f (4*m*Fintype.card Q) β (C*m/Fintype.card Q) J

theorem Climb.doubling (a : Climb δ f r₀ β C J)
    (pm : 0 < m) (sm : r₀ ≤ m) (mn : m ≤ Fintype.card Q)
    (lp : p.length ≤ 2*m*Fintype.card Q) (high : β ≤ X) (start : carries δ f p X) :
    ∃ (w : List A) (Z : ℝ), w.length ≤ 2*(2*m)*Fintype.card Q ∧
      β ≤ Z ∧ carries δ f w Z ∧
      β*Fintype.card Q ≤ C*(6*m+altitude δ w Z J-altitude δ p X J) := by
  have room : p.length+m*(2*Fintype.card Q) ≤ 4*m*Fintype.card Q := by
    nlinarith only [lp]
  obtain ⟨w,Z,lw,hz,put,bill⟩ := (a m sm mn).iter room high start
  refine ⟨w,Z,by nlinarith only [lw,room],hz,put,?_⟩
  have pn : 0 < (Fintype.card Q:ℝ) := Nat.cast_pos.mpr (pm.trans_le mn)
  rw [← mul_div_assoc,le_div_iff₀ pn] at bill
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr pm : 0 < (m:ℝ))
  linarith only [bill]

theorem Climb.stages (a : Climb δ f r₀ β C J)
    (mf : β*Fintype.card Q ≤ mass f)
    (pr : 0 < r₀) (bound : 2^k*r₀ ≤ Fintype.card Q) :
    ∃ (w : List A) (Z : ℝ), w.length ≤ 2*(2^k*r₀)*Fintype.card Q ∧
      β ≤ Z ∧ carries δ f w Z ∧
      k*β*Fintype.card Q ≤
        C*(6*((2:ℝ)^k*r₀-r₀)+altitude δ w Z J-altitude δ [] β J) := by
  induction k with
  | zero =>
    have np : 0 < Fintype.card Q := pr.trans_le (by simpa using bound)
    have non : (univ : Finset Q).Nonempty := univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp np)
    have mark : carries δ f [] β := by
      by_contra! missing
      unfold carries at missing
      push Not at missing
      have bad : mass f < ∑ _x : Q, β :=
        sum_lt_sum_of_nonempty non fun x _ ↦ by simpa using missing x
      rw [sum_const,nsmul_eq_mul,card_univ] at bad
      linarith only [bad,mf]
    exact ⟨[],β,by simp,le_rfl,mark,by simp⟩
  | succ k ih =>
    rw [pow_succ,Nat.mul_right_comm] at bound
    have prev : 2^k*r₀ ≤ Fintype.card Q := by omega
    obtain ⟨u,X,lu,hq,hx,paid⟩ := ih prev
    have wide : r₀ ≤ 2^k*r₀ := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨w,Z,lw,hz,mark,bill⟩ := a.doubling (pr.trans_le wide) wide prev lu hq hx
    refine ⟨w,Z,?_,hz,mark,?_⟩
    · rw [pow_succ]
      convert lw using 1
      ring
    rw [Nat.cast_succ,pow_succ]
    push_cast at bill
    linarith only [paid,bill]

#print axioms Climb.stages

end Cerny180.Twin
