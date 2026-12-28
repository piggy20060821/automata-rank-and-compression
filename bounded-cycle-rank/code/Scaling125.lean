/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Motion125

/-!
# Charging signed tests in proportion to their duration
-/

@[expose] public section

noncomputable section

namespace Cerny125

open Finset Cerny104 Cerny105 Cerny123 Cerny124 Cerny110

variable {Q A : Type*} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y z : Q} {u v w : List A}
    {f g d : Q → ℝ} {a b c h k L M R t s : ℝ}

variable {I : Type*} {S : Finset I} {U : I → List A} {a' r : I → ℝ}
    {p q : Q} {b' : Q → ℝ}

/-- The same signed coefficient admits different positive testing prices. -/
theorem normalize (e : ∑ i ∈ S, a' i = 0) (r0 : ∀ i ∈ S, 0 < r i)
    (r1 : ∀ i ∈ S, r i ≤ 1) (budget : ∑ i ∈ S, |a' i| * r i ≤ 1) :
    ∃ d : I → ℝ, Signal S (fun i ↦ |a' i| / r i) d ∧
      ∀ i ∈ S, |a' i| / r i * d i = a' i := by
  let d (i : I) := if 0 ≤ a' i then r i else -r i
  have eq (i) (m : i ∈ S) : |a' i| / r i * d i = a' i := by
    unfold d
    split
    next l => rw [abs_of_nonneg l,div_mul_cancel₀ _ (r0 i m).ne']
    next l => rw [mul_neg,div_mul_cancel₀ _ (r0 i m).ne',abs_of_neg (not_le.mp l),neg_neg]
  refine ⟨d,⟨fun i m ↦ div_nonneg (abs_nonneg _) (r0 i m).le,?_,?_,?_⟩,eq⟩
  · intro i m
    unfold d
    split <;> simpa only [abs_neg,abs_of_pos (r0 i m)] using r1 i m
  · exact (sum_congr rfl eq).trans e
  apply le_trans (le_of_eq _) budget
  apply sum_congr rfl
  intro i m
  have y : d i ^ 2 = r i ^ 2 := by unfold d; split <;> simp
  rw [y,pow_two,← mul_assoc,div_mul_cancel₀ _ (r0 i m).ne']

/-- Sum the costs of one initial path and a separating list of continuations. -/
theorem length_price (T : Finset (List A)) (S : Finset I) (U : I → List A)
    (P : I → ℝ) (nn : ∀ i ∈ S, 0 ≤ P i) {n : ℕ} (l : w.length ≤ n - 1)
    (m : T.card ≤ n) (j : ∑ v ∈ T, v.length ≤ n.choose 2) :
    (∑ vi ∈ T ×ˢ S, P vi.2 * ((w ++ U vi.2 ++ vi.1).length:ℝ)) ≤
      n * ∑ i ∈ S, P i * (2*(n:ℝ) + (U i).length) := by
  rw [sum_product,sum_comm,mul_sum]
  apply sum_le_sum
  intro i a
  change (∑ v ∈ T, P i * ((w ++ U i ++ v).length : ℝ)) ≤ _
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (nn i a)
  rw [← Nat.cast_sum]
  norm_cast
  simp only [List.length_append,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [Nat.choose_two_right] at j
  have h : T.card * w.length ≤ n*n := Nat.mul_le_mul m (by omega)
  have k := Nat.mul_le_mul_right (U i).length m
  have b : n * (n-1) ≤ n*n := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc]
  omega

/-- A single signed relation with nonnegative input weights gives a common price. -/
theorem Routes.enough (D : Routes δ S a' U b' p q) (sc : TransitiveAction δ)
    (H : Links δ p q) (size : 2 ≤ Fintype.card Q) (r0 : ∀ i ∈ S, 0 < r i)
    (r1 : ∀ i ∈ S, r i ≤ 1) (budget : ∑ i ∈ S, |a' i| * r i ≤ 1) :
    Enough I (List A) δ
      (Fintype.card Q * ∑ i ∈ S, |a' i| / r i * (2*(Fintype.card Q:ℝ)+(U i).length)) := by
  obtain ⟨d,P,e⟩ := normalize D.center r0 r1 budget
  have D' : Routes δ S (fun i ↦ |a' i| / r i * d i) U b' p q := by
    refine ⟨D.nn,D.reaches,fun x F ↦ ?_⟩
    rw [← D.rule x F]
    exact sum_congr rfl fun i m ↦ by rw [e i m]
  obtain ⟨T,ts,tb,tc⟩ := H.short
  obtain ⟨x,high⟩ := D.reaches
  intro f nn h _ _ eq
  have find : ∃ z, h ≤ f z := by
    by_contra! bad
    have pos : 0 < Fintype.card Q := by omega
    have lt : mass f < ∑ _x : Q, h :=
      sum_lt_sum_of_nonempty (card_pos.mp (by simpa using pos)) (fun x _ ↦ bad x)
    rw [sum_const,nsmul_eq_mul,card_univ] at lt
    linarith
  obtain ⟨z,hz⟩ := find
  obtain ⟨w,l,a⟩ := sc.short z x
  rw [← a] at high
  exact ⟨T,S,_,_,_,fun _ _ ↦ P,D'.detect nn hz high T tc,
    length_price T S U _ P.nn l ts tb⟩

/-- The output is a genuine word no worse in rank than the supplied target. -/
theorem Routes.price (D : Routes δ S a' U b' p q) (sc : TransitiveAction δ)
    (H : Links δ p q) (size : 2 ≤ Fintype.card Q) (r0 : ∀ i ∈ S, 0 < r i)
    (r1 : ∀ i ∈ S, r i ≤ 1) (budget : ∑ i ∈ S, |a' i| * r i ≤ 1) (v : List A) :
    ∃ w, (out δ w).card ≤ (out δ v).card ∧
      2*(w.length:ℝ)^3 ≤ 27*(Fintype.card Q *
        ∑ i ∈ S, |a' i| / r i * (2*(Fintype.card Q:ℝ)+(U i).length)) *
          (Fintype.card Q:ℝ)^2*((Fintype.card Q).choose 2:ℝ)^2 := by
  apply (D.enough sc H size r0 r1 budget).cost _ size v
  exact mul_nonneg (by positivity) (sum_nonneg fun i m ↦
    mul_nonneg (div_nonneg (abs_nonneg _) (r0 i m).le) (by positivity))

#print axioms Routes.price

end Cerny125
