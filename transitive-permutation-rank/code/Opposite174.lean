/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Laws174
public import Balls174

/-!
# Common probabilities and the exclusion of odd closed walks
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

/-- The merger relation on a set with the diagonal removed. -/
def Edge (δ : A → Q → Q) (S : Finset Q) (T : ℕ) (x y : Q) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ y ∈ near δ S T x

omit [Fintype Q] [DecidableEq Q] in
theorem Edge.symm : Reversible (Edge δ S T) := by
  rintro x y ⟨hx,hy,n,ne⟩
  exact ⟨hy,hx,n.symm,mem_near.mpr ⟨hx,(mem_near.mp ne).2.swap⟩⟩

/-- Total weight of samples containing both labels. -/
def both (π : I → ℝ) (Y : I → Finset Q) (x y : Q) : ℝ :=
  avg π fun i ↦ ones (Y i) x * ones (Y i) y

omit [Fintype Q] in
theorem Stable.both (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (ne : x ≠ y) (meet : MeetBy δ T x y) :
    Events.both π Y x y ≤ θ * T := by
  obtain ⟨u,cost,eq⟩ := meet
  have t (i : I) : ones (Y i) x * ones (Y i) y ≤
      ((Y i).card : ℝ) - (go δ (Y i) u).card := by
    have h : (go δ (Y i) u).card ≤ (Y i).card := go_le ..
    have h₀ : (0:ℝ) ≤ (Y i).card - ((go δ (Y i) u).card : ℝ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr h)
    by_cases hx : x ∈ Y i
    · by_cases hy : y ∈ Y i
      · have small : (go δ (Y i) u).card < (Y i).card :=
          lt_of_not_ge (fun z ↦ ne (go_inj z hx hy eq))
        have k : ((go δ (Y i) u).card : ℝ)+1 ≤ (Y i).card := by exact_mod_cast small
        simp only [ones,hx,hy,ite_true,mul_one]
        linarith only [k]
      simpa [ones,hy] using h₀
    simpa [ones,hx] using h₀
  exact (hp.mono t).trans ((st u).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cost) pt))

/-- Error of the alternating assignment along a path of prescribed parity. -/
def error (S : Finset Q) (d : ℕ) (x y : Q) : ℝ :=
  |ones S x - (if d%2 = 0 then ones S y else 1 - ones S y)|

omit [Fintype Q] in
theorem error_triangle (S : Finset Q) (d : ℕ) (x y z : Q) :
    error S (d+1) x z ≤ error S 1 x y + error S d y z := by
  unfold error
  have h₁ : ¬ (1:ℕ)%2 = 0 := by decide
  rw [ite_eq_right h₁]
  rcases Nat.mod_two_eq_zero_or_one d with h|h
  · rw [ite_eq_right (show ¬ (d+1)%2 = 0 by omega),ite_eq_left h]
    simpa only [show 1 - ones S y - (1 - ones S z) = -(ones S y - ones S z) by ring,
      abs_neg] using abs_sub_le (ones S x) (1 - ones S y) (1 - ones S z)
  rw [ite_eq_left (show (d+1)%2 = 0 by omega),ite_eq_right (show ¬ d%2 = 0 by omega)]
  simpa only [show 1 - ones S y - ones S z = -(ones S y - (1 - ones S z)) by ring,
    abs_neg] using abs_sub_le (ones S x) (1 - ones S y) (ones S z)

omit [Fintype Q] in
theorem error_one (hp : Law π) (Y : I → Finset Q) (x y : Q) :
    avg π (fun i ↦ error (Y i) 1 x y) = 1 - hit π Y x - hit π Y y + 2 * both π Y x y := by
  have t (i : I) : error (Y i) 1 x y =
      1 - ones (Y i) x - ones (Y i) y + 2 * (ones (Y i) x * ones (Y i) y) := by
    by_cases hx : x ∈ Y i <;> by_cases hy : y ∈ Y i <;> norm_num [error,ones,hx,hy]
  simp only [t,avg_add,avg_sub,hp.constant,avg_mul,hit,both]

omit [Fintype Q] in
/-- Equation (10). The events of the two endpoints are approximately complementary. -/
theorem Stable.opposite (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (lo : ∀ x ∈ S, a ≤ hit π Y x) (adj : Edge δ S T x y) :
    avg π (fun i ↦ error (Y i) 1 x y) ≤ 1-2*a+2*θ*T := by
  obtain ⟨hx,hy,ne,h⟩ := adj
  rw [error_one hp]
  linarith only [lo x hx,lo y hy,st.both hp pt ne (mem_near.mp h).2]

omit [Fintype Q] in
theorem path_error {R : Q → Q → Prop} (hp : Law π)
    (ok : ∀ x y, R x y → avg π (fun i ↦ error (Y i) 1 x y) ≤ ε)
    (path : Walk R j x y) :
    avg π (fun i ↦ error (Y i) j x y) ≤ j * ε := by
  induction j generalizing x with
  | zero =>
    rw [Walk] at path
    subst x
    simp [error,hp.constant]
  | succ j ih =>
    rw [Walk] at path
    obtain ⟨z,xz,rest⟩ := path
    have q := hp.mono (fun i ↦ error_triangle (Y i) j x z y)
    rw [avg_add] at q
    rw [Nat.cast_succ]
    linarith only [q,ok _ _ xz,ih rest]

omit [Fintype Q] in
theorem Stable.girth (st : Stable δ π Y θ) (hp : Law π) (pt : 0 ≤ θ)
    (lo : ∀ x ∈ S, a ≤ hit π Y x) (small : (2*(h:ℝ)+1)*(1-2*a+2*θ*T) < 1) :
    Cerny174.Girth (Edge δ S T) h := by
  intro x d len odd path
  have q := path_error hp (fun _ _ a ↦ st.opposite hp pt lo a) path
  have one (i : I) : error (Y i) d x x = 1 := by
    have u : ¬ d%2 = 0 := by omega
    by_cases hx : x ∈ Y i <;> norm_num [error,ones,hx,u]
  simp only [one,hp.constant] at q
  by_cases pos : 0 ≤ 1-2*a+2*θ*T
  · have m : (d:ℝ) ≤ 2*h+1 := by exact_mod_cast len
    exact not_le.mpr small (q.trans (mul_le_mul_of_nonneg_right m pos))
  have m := mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ) ≤ d by positivity) (le_of_not_ge pos)
  linarith only [q,m]

#print axioms Edge.symm
#print axioms Stable.opposite
#print axioms Stable.girth

end Cerny174.Events
