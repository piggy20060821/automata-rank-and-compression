/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RedirectMass155

/-!
# Extracting a physical window from a small mass drop

A single heavy coordinate can be sent to any chosen vertex. The resulting row is
still feasible, so repairing it charges all edges of the chosen vertex to one
and the same score maximizer. This yields a bound on the total number of edges
that have to be excluded during the window selection.
-/

@[expose] public section

noncomputable section

namespace Cerny155.Redirect

open Finset Cerny104
open scoped Classical

variable {Q A : Type*} [Fintype Q] {r : Q → ℕ} {X : Finset Q} {x y : Q}
    {δ : A → Q → Q} {H T p q b k h E M e : ℕ} {u v : List A}

def Heavy (r : Q → ℕ) : Finset Q := univ.filter (fun x ↦ r x = 2)

theorem heavy_mem : x ∈ Heavy r ↔ r x = 2 := by simp [Heavy]

variable [DecidableEq Q]

theorem Safe.down (s : Safe δ T r) (ht : H ≤ T) : Safe δ H r :=
  fun v hv ↦ s v (hv.trans ht)

/-- The mass surplus cannot exceed the surplus of heavy points over their neighbours. -/
theorem Safe.surplus (s : Safe δ H r) :
    total r + ((Heavy r).biUnion (near δ H)).card ≤ Fintype.card Q + (Heavy r).card := by
  let D := (Heavy r).biUnion (near δ H)
  have z (x : Q) (m : x ∈ D) : r x = 0 := by
    obtain ⟨y,a,t⟩ := mem_biUnion.mp m
    have h := s.pair t
    rw [heavy_mem.mp a] at h
    omega
  have per (x : Q) (_ : x ∈ univ) : r x + (if x ∈ D then 1 else 0) ≤
      1 + (if x ∈ Heavy r then 1 else 0) := by
    have a := s.cap x
    by_cases m : x ∈ D
    · simp only [ite_eq_left m,z x m]
      omega
    rw [ite_eq_right m]
    simp only [heavy_mem]
    split <;> omega
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole] at t
  simpa [total] using t

/-- One target of weight two forbids any positive weight on all its protected neighbours. -/
theorem Safe.missing (s : Safe δ H r) (m : r y = 2) (X : Finset Q) :
    2 * (slotsOf (near δ H) X y).card ≤ loss X r := by
  let B := slotsOf (near δ H) X y
  have e (x : Q) (hx : x ∈ B) : 2 - r x = 2 := by
    have z := s.pair (x:=x) (y:=y) (mem_filter.mp hx).2
    omega
  have i : B ⊆ X := filter_subset _ _
  have t := sum_le_sum_of_subset (f:=fun x ↦ 2-r x) i
  rw [sum_congr rfl e,sum_const,smul_eq_mul,Nat.mul_comm] at t
  exact t

theorem Best.degree (sc : Cerny110.TransitiveAction δ)
    (s : Safe δ (H + (Fintype.card Q - 1)) r) (m : r x = 2)
    (cap : ∀ w, Safe δ H w → total w ≤ total r + e)
    (b : Best (near δ H) univ p q X) (lt : p < q)
    (budget : q * e < (q-p)*(2*(E+1))) (y : Q) :
    (slotsOf (near δ H) X y).card ≤ E := by
  obtain ⟨v,d,t⟩ := sc.short x y
  have a := s.shift (H:=H) (u:=v) (by omega)
  have u := origin_le δ v r x
  rw [t,m] at u
  have f := a.missing (le_antisymm (a.cap y) u) X
  have j := b.gain lt a
  rw [total_send] at j
  have z := Nat.mul_le_mul_left q (cap _ (a.paint (b.independent lt)))
  rw [Nat.mul_add] at z
  by_contra! large
  have k : (q-p)*(2*(E+1)) ≤ (q-p)*loss X (send δ v r) :=
    Nat.mul_le_mul_left (q-p) ((Nat.mul_le_mul_left 2 large).trans f)
  omega

/-- Direct finite extraction from a witness row at the longer horizon and
a mass upper bound at the shorter one. No sequence of ranking witnesses is used. -/
theorem pressure (sc : Cerny110.TransitiveAction δ)
    (s : Safe δ (H + (Fintype.card Q - 1)) r)
    (cap : ∀ w, Safe δ H w → total w ≤ total r + e)
    (more : Fintype.card Q < total r)
    (lt : p < q) (order : k*h ≤ H)
    (budget : q*e < (q-p)*(2*(E+1)))
    (price : Fintype.card Q * E < k * (b+1))
    (size : M + p*b + (q-p)*Fintype.card Q + q*Fintype.card Q ≤ q*total r) :
    ∃ L S, L+h ≤ H ∧ M ≤ p*S.card ∧ Window δ S L h := by
  have small := s.down (Nat.le_add_right H (Fintype.card Q - 1))
  have first := small.surplus
  have pos : 0 < (Heavy r).card := by omega
  obtain ⟨x,m⟩ := card_pos.mp pos
  obtain ⟨X,best⟩ := best_exists (near δ H) univ p q
  have deg := best.degree sc s (heavy_mem.mp m) cap lt budget
  have win := best.wins (Heavy r) (subset_univ _)
  have g := Nat.mul_le_mul_left q first
  rw [Nat.mul_add,Nat.mul_add] at g
  have d := Nat.mul_le_mul_left (q-p) (card_le_univ (Heavy r))
  rw [Nat.sub_mul,Nat.sub_mul] at d
  rw [Nat.sub_mul] at size
  have a := Nat.mul_le_mul_right (Fintype.card Q) lt.le
  have i := Nat.mul_le_mul_right (Heavy r).card lt.le
  have z : M + p*b + q*(X.biUnion (near δ H)).card ≤ p*X.card := by omega
  obtain ⟨L,S,t,_,v,u⟩ := extract lt order (best.independent lt) deg price z
  exact ⟨L,S,t,v,u⟩

#print axioms Best.degree
#print axioms pressure

end Cerny155.Redirect
