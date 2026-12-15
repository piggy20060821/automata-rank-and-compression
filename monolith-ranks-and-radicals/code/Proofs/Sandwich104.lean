/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Returning a distinguishing product to an idempotent corner
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Sandwich

variable {P : Type*} [Monoid P]

/-- Relations preserved by all two-sided contexts, in which the identity of a corner
    is distinct from every other element of the corner. -/
structure Test (P : Type*) [Monoid P] where
  r : P → P → Prop
  symm : ∀ {a b}, r a b → r b a
  cut : ∀ {a b}, r a b → ∀ x y, r (x * a * y) (x * b * y)
  corner : ∀ {e c}, e * e = e → e * c = c → c * e = c → r e c → e = c

variable [Finite P]

private lemma repeats (p : P) : ∃ i k : ℕ, p ^ i = p ^ (i + (k+1)) := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ p ^ n)
  rcases lt_or_gt_of_ne hne with hij|hji
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact ⟨i,k,he⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hji
  exact ⟨j,k,he.symm⟩

omit [Finite P] in
lemma both_pow {s u v : P} (h : s = u * s * v) (j : ℕ) :
    s = u ^ j * s * v ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      s = u * s * v := h
      _ = u * (u ^ j * s * v ^ j) * v := by exact congrArg (fun a ↦ u * a * v) ih
      _ = u ^ (j+1) * s * v ^ (j+1) := by rw [pow_succ' u,pow_succ v]; simp [mul_assoc]

theorem return_left {s u v : P} (h : s = u * s * v) : ∃ k : ℕ, u ^ (k+1) * s = s := by
  obtain ⟨j,k,hv⟩ := repeats v
  refine ⟨k,?_⟩
  calc
    _ = u ^ (k+1) * (u ^ j * s * v ^ j) := congrArg _ (both_pow h j)
    _ = u ^ (j+(k+1)) * s * v ^ (j+(k+1)) := by
      rw [hv, Nat.add_comm j (k+1),pow_add u (k+1) j]; simp [mul_assoc]
    _ = s := (both_pow h _).symm

theorem return_right {s u v : P} (h : s = u * s * v) : ∃ k : ℕ, s * v ^ (k+1) = s := by
  obtain ⟨j,k,hu⟩ := repeats u
  refine ⟨k,?_⟩
  calc
    _ = u ^ j * s * v ^ j * v ^ (k+1) := congrArg (· * v ^ (k+1)) (both_pow h j)
    _ = u ^ (j+(k+1)) * s * v ^ (j+(k+1)) := by rw [hu,pow_add v j (k+1)]; simp [mul_assoc]
    _ = s := (both_pow h _).symm

theorem corner_step (T : Test P) {a b s p q d f : P} (hab : T.r a b)
    (hs : s = p * s * q * a * (d * s * f)) :
    p * s * q * a * (d * s * f) = p * s * q * b * (d * s * f) := by
  let u := s * q * a * d
  let v := s * q * b * d
  have h : s = p * s * (q * a * d * s * f) := by simpa [mul_assoc] using hs
  obtain ⟨j,hj⟩ := return_right h
  have uret : s = u * s * (f * (q * a * d * s * f) ^ j) := by
    rw [pow_succ'] at hj
    simpa [u,mul_assoc] using hj.symm
  obtain ⟨k,hk⟩ := return_left uret
  let e := u ^ (k+1)
  let c := u ^ k * v * e
  have eu : e * u = u := by
    change e * (s * q * a * d) = s * q * a * d
    simp only [← mul_assoc]
    rw [show e * s = s from hk]
  have ev : e * v = v := by
    change e * (s * q * b * d) = s * q * b * d
    simp only [← mul_assoc]
    rw [show e * s = s from hk]
  have ee : e * e = e := by
    calc
      _ = e * (u * u ^ k) := by rw [← pow_succ']
      _ = e := by rw [← mul_assoc,eu,← pow_succ']
  have ec : e * c = c := by
    simp only [c,← mul_assoc]
    rw [show e * u ^ k = u ^ k * e from (pow_mul_comm u (k+1) k)]
    rw [mul_assoc _ e,ev]
  have ce : c * e = c := by rw [show c = u ^ k * v * e from rfl, mul_assoc _ e,ee]
  have hec : T.r e c := by
    have h0 : T.r u v := T.cut hab (s*q) d
    have h1 := T.cut h0 (u ^ k) e
    rw [← pow_succ,show u ^ (k+1) = e from rfl,ee] at h1
    exact h1
  have eq := T.corner ee ec ce hec
  have hv' : u ^ k * v * s = s := by
    have hh := congrArg (· * s) eq.symm
    change u ^ k * v * e * s = e * s at hh
    rw [mul_assoc _ e,show e * s = s from hk] at hh
    exact hh
  have huv : u * s = v * s := by
    calc
      _ = u * (u ^ k * v * s) := congrArg (u * ·) hv'.symm
      _ = v * s := by rw [← mul_assoc,← mul_assoc,← pow_succ',show u^(k+1)=e from rfl,ev]
  simpa [u,v,mul_assoc] using congrArg (fun x ↦ p * x * f) huv

end Sandwich

end Cerny104
