/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import DyadicScale

/-!
# Explicit subexponential length for every sufficiently large dimension

All exponents and logarithms in the statements are natural numbers.
-/

@[expose] public section

namespace ThreeRead

theorem load_mono {a b : ℕ} (h : a ≤ b) : load a ≤ load b :=
  Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) h) _)

theorem load_upper (n : ℕ) : n ≤ 2^load n := by
  have h : n ≤ load n := by
    unfold load
    exact Nat.le_mul_of_pos_right n (Nat.pow_pos (Nat.pow_pos (by decide)))
  exact h.trans (Nat.lt_two_pow_self.le)

theorem choose_scale {K : ℕ} (big : 16 < K) :
    ∃ r, 0 < r ∧ 2^load r < K ∧ K ≤ 2^load (r+1) := by
  have admits : ∃ t, K ≤ 2^load t := ⟨K,load_upper K⟩
  have hit := Nat.find_spec admits
  have bound : 1 < Nat.find admits := by
    by_contra! e
    have h : K ≤ 2^load 1 := hit.trans (Nat.pow_le_pow_right (by decide) (load_mono e))
    exact big.not_ge (h.trans (by decide))
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find admits ≠ 0 by omega)
  refine ⟨r,by omega,lt_of_not_ge (Nat.find_min admits (show r < Nat.find admits by omega)),?_⟩
  rw [hr] at hit
  exact hit

theorem next_load {r : ℕ} (pr : 0 < r) : load (r+1) ≤ 8 * load r := by
  calc
    _ = (r + 1) * (2^r * 2)^2 := by rw [load,pow_succ 2 r]
    _ ≤ (2*r) * (2^r * 2)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = 8 * load r := by unfold load; ring

theorem scale_bound {K r : ℕ} (pr : 0 < r) (before : 2^load r < K) :
    cost (r+1)^2 ≤ 307328 * Nat.log 2 K * Nat.log 2 (Nat.log 2 K) := by
  have lo := Nat.le_log_of_pow_le (by decide : 1 < 2) before.le
  have ll : (r+1) ≤ Nat.log 2 (Nat.log 2 K) := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      _ ≤ 2^(r*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^r)^2 := pow_mul _ _ _
      _ ≤ load r := Nat.le_mul_of_pos_left _ pr
      _ ≤ _ := lo
  calc
    _ = 38416 * load (r+1) * (r+1) := by unfold cost load; ring
    _ ≤ 38416 * (8 * Nat.log 2 K) * Nat.log 2 (Nat.log 2 K) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((next_load pr).trans (Nat.mul_le_mul_left 8 lo))) ll
    _ = _ := by ring

/-- Every dimension K beyond 16 admits a binary integer generator
with 1/8 of the block length in disjoint signed recovery triples per coordinate. -/
theorem short_design (K : ℕ) (big : 16 < K) :
    ∃ a : ℕ, a^2 ≤ 307328 * Nat.log 2 K * Nat.log 2 (Nat.log 2 K) ∧
      Available (Fin K) (2^(2^a)) := by
  obtain ⟨r,pr,before,fit⟩ := choose_scale big
  exact ⟨cost (r+1), scale_bound pr before, dyadic (Nat.succ_pos _) fit⟩

theorem squeeze {t r : ℕ} (pt : 0 < t) (large : 1568*r ≤ t+1) :
    cost (t+1) * r ≤ load t := by
  have hi : 1568*r ≤ 2^(t+1) := large.trans (Nat.lt_two_pow_self.le)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc
    _ = (t+1) * 2^(t+1) * (1568*r) := by unfold cost; ring
    _ ≤ (t+1) * 2^(t+1) * 2^(t+1) := Nat.mul_le_mul_left _ hi
    _ = load (t+1) := by unfold load; ring
    _ ≤ _ := next_load pt

/-- A uniform integer form of n ≤ exp(K^o(1)). -/
theorem subexponential (r : ℕ) :
    ∃ N : ℕ, ∀ K ≥ N, ∃ e : ℕ, e^r ≤ K ∧ Available (Fin K) (2^e) := by
  refine ⟨(2^load (1568*r)) + 17, fun K h ↦ ?_⟩
  obtain ⟨t,pt,before,fit⟩ := choose_scale (K := K) ((Nat.le_add_left 17 _).trans h)
  have large : 1568*r ≤ t + 1 := by
    by_contra! e
    have bad := fit.trans (Nat.pow_le_pow_right (by decide) (load_mono e.le))
    omega
  refine ⟨2^cost (t+1), ?_, dyadic (Nat.succ_pos _) fit⟩
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (squeeze pt large)).trans before.le

end ThreeRead
