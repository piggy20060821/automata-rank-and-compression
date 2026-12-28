/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Universal

/-!
# Relative distance and a nonadaptive decoder using a fixed number of unbiased bits
-/
@[expose] public section
noncomputable section
namespace ThreeRead.Design

open Finset
open scoped Classical

variable {I M : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M]
    {n m L : ℕ} (d : Design I n m)

/-- Every two distinct messages differ on at least one site of each of m disjoint triples. -/
theorem distance (x z : I → M) (diff : x ≠ z) :
    m ≤ d.errors x (d.encode z) := by
  obtain ⟨i, ne⟩ : ∃ i, z i ≠ x i := by
    by_contra! h
    exact diff (funext h).symm
  have h := d.charge x (d.encode z) i
  simpa [good, exact_read, ne] using h

def residue (pos : 0 < m) (p : Fin L) : Fin m :=
  ⟨p.val % m, Nat.mod_lt _ pos⟩

theorem residue_bound (pos : 0 < m) (L : ℕ) (s : Finset (Fin m)) :
    #{p : Fin L | residue pos p ∈ s} ≤ s.card * (L / m + 1) := by
  rw [← card_range (L / m + 1), ← card_product]
  refine card_le_card_of_injOn (fun p ↦ (residue pos p, p.val / m)) ?_ ?_
  · intro p hp
    exact mem_product.mpr ⟨(mem_filter.mp hp).2, mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right p.isLt.le))⟩
  · intro p _ q _ eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply Fin.ext
    have u : p.val % m = q.val % m := congrArg Fin.val a
    calc
      p.val = p.val % m + m * (p.val / m) := (Nat.mod_add_div _ _).symm
      _ = q.val := by rw [u, b, Nat.mod_add_div]

theorem loss_bound {f : ℕ} (large : 4*m ≤ L) (small : 5*f ≤ m) :
    4*(f*(L / m + 1)) ≤ L := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5)
  calc
    _ = 4*((5*f)*(L / m + 1)) := by ring
    _ ≤ 4*(m*(L / m + 1)) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ small)
    _ ≤ 5*L := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mul_div_le L m
      omega

/-- Use a uniform integer from a power-of-two interval, then reduce it modulo m. -/
theorem fair_bits (pos : 0 < m) (size : 8*m = n)
    (x : I → M) (y : Fin n → M) (j : I) (bad : 40 * d.errors x y ≤ n) :
    let L := 2^(Nat.clog 2 m + 2)
    3*L ≤ 4*#{p : Fin L | d.read y j (residue pos p) = x j} := by
  let L := 2^(Nat.clog 2 m + 2)
  let s := univ.filter (fun p ↦ ¬ d.read y j p = x j)
  have app := card_filter_add_card_filter_not (s := univ) (fun p ↦ d.read y j p = x j)
  rw [card_univ, Fintype.card_fin] at app
  change d.good x y j + s.card = m at app
  have hit := d.charge x y j
  have small : 5*s.card ≤ m := by omega
  have large : 4*m ≤ L := by
    rw [show L = 2^(Nat.clog 2 m)*4 by simp [L,pow_add], Nat.mul_comm 4]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) m)
  have bound := (Nat.mul_le_mul_left 4 (residue_bound pos L s)).trans (loss_bound large small)
  simp only [s, mem_filter, mem_univ, true_and] at bound
  have split := card_filter_add_card_filter_not (s := univ)
    (fun p : Fin L ↦ d.read y j (residue pos p) = x j)
  rw [card_univ, Fintype.card_fin] at split
  change 3 * L ≤ 4 * #{p : Fin L | d.read y j (residue pos p) = x j}
  omega

end ThreeRead.Design

namespace ThreeRead
open Finset
open scoped Classical
universe u

/-- One integer design gives both uniform and fixed-bit decoding, even in additive groups. -/
theorem group_code (K : ℕ) (big : 16 < K) :
    ∃ a n m : ℕ, a^2 ≤ 307328 * Nat.log 2 K * Nat.log 2 (Nat.log 2 K) ∧
      8*m = n ∧ n ≤ 2^(2^a) ∧
      ∃ (d : Design (Fin K) n m) (pos : 0 < m), ∀ (M : Type u) [AddCommGroup M],
        Function.Injective (d.encode (M := M)) ∧
        (∀ x z : Fin K → M, x ≠ z → m ≤ d.errors x (d.encode z)) ∧
        ∀ (x : Fin K → M) (y : Fin n → M) (j : Fin K),
          m ≤ d.good x y j + d.errors x y ∧
          (32 * d.errors x y ≤ n → 3 * m ≤ 4 * d.good x y j) ∧
          (40 * d.errors x y ≤ n →
            let L := 2^(Nat.clog 2 m + 2)
            3*L ≤ 4 * #{p : Fin L | d.read y j (Design.residue pos p) = x j}) := by
  obtain ⟨a,bound,n,m,pos,size,price,⟨d⟩⟩ := short_design K big
  refine ⟨a,n,m,bound,size,price,d,pos,?_⟩
  intro M inst
  exact ⟨d.injective pos, d.distance, fun x y j ↦
    ⟨d.charge x y j, d.reliable size x y j, d.fair_bits pos size x y j⟩⟩

end ThreeRead
