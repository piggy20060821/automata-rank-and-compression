/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import IntegerDesigns
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Log

/-!
# Integer length estimates for a dyadic scale
-/

@[expose] public section

namespace ThreeRead

theorem room {d h s : ℕ} (ok : h * (s + 1) ≤ d) : s^h ≤ d.choose h := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos h)
  calc
    _ ≤ h^h * s^h := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (h * s)^h := (Nat.mul_pow _ _ _).symm
    _ ≤ (d + 1 - h)^h := Nat.pow_le_pow_left (by rw [Nat.mul_add, Nat.mul_one] at ok; omega) _
    _ ≤ d.descFactorial h := Nat.pow_sub_le_descFactorial _ _
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose _ _

theorem layer_cost {d k l : ℕ} (pd : 2 ≤ d) (small : k + 1 ≤ l) :
    d.choose k + 1 ≤ d^l := by
  have pos : 0 < d^k := Nat.pow_pos (by omega)
  calc
    _ ≤ d^k + 1 := Nat.add_le_add_right (Nat.choose_le_pow _ _) 1
    _ ≤ d^k * 2 := by omega
    _ ≤ d^k * d := Nat.mul_le_mul_left _ pd
    _ = d^(k+1) := (Nat.pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) small

theorem cap_cost {D p q : ℕ} (pos : 0 < D) (hp : p ≤ D) (hq : q ≤ D) :
    cap p q ≤ 2^(16 * D^8) := by
  have h1 : D ≤ D^8 := Nat.le_self_pow (by decide) _
  have h2 : D^2 ≤ D^8 := Nat.pow_le_pow_right pos (by decide)
  have h4 : D^4 ≤ D^8 := Nat.pow_le_pow_right pos (by decide)
  have pw : width p ≤ 4 * D^8 := by
    unfold width
    have := Nat.pow_le_pow_left hp 2
    have := Nat.pow_le_pow_left hp 4
    have := Nat.pow_le_pow_left hp 8
    omega
  calc
    _ ≤ (2^8 * 2^width p) * (2^2)^q := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
        (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(8 + width p + 2*q) := by rw [← pow_add, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem nearby_three {s : ℕ} (hs : 2 ≤ s) :
    s ≤ 3^(Nat.clog 3 s) ∧ 3^(Nat.clog 3 s) ≤ 3 * s := by
  have h := Nat.clog_pos (by decide : 1 < 3) (show 1 < s by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have low : 3^k < s :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  exact ⟨Nat.le_pow_clog (by decide) _,
    by rw [hk, pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ low.le⟩

theorem enough {s h : ℕ} (ps : 2 ≤ s) (hs : h ≤ 6 * s^2) : h * (s+1) ≤ s^8 := by
  have hh : 12 ≤ s^5 := (show 12 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left ps _)
  calc
    _ ≤ (6 * s^2) * (2 * s) := Nat.mul_le_mul hs (by omega)
    _ = s^3 * 12 := by ring
    _ ≤ s^3 * s^5 := Nat.mul_le_mul_left _ hh
    _ = s^8 := by ring

theorem parameters {s u v : ℕ} (ps : 2 ≤ s) (a : 2^u = 2 * s)
    (b : s ≤ 3^v) (c : 3^v ≤ 3*s) :
    ∃ h, h + 1 = 2^u * 3^v ∧ s^2 ≤ h ∧ h ≤ 6 * s^2 := by
  have h2 : 1 ≤ s^2 := Nat.pow_pos (by omega)
  have l : 2 * s^2 ≤ 2^u * 3^v := by
    rw [a, pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ b
  have r : 2^u * 3^v ≤ 6 * s^2 := by
    rw [a]
    exact (Nat.mul_le_mul_left _ c).trans (le_of_eq (by ring))
  exact ⟨2^u * 3^v - 1, by omega, by omega, by omega⟩

theorem layer_scale {s u v : ℕ} (ps : 2 ≤ s) (a : 2^u = 2 * s)
    (b : 3^v ≤ 3*s) :
    lengthCap (s^8) u v ≤ 2^(16 * ((s^8)^(3*s))^8) := by
  have hd : 2 ≤ s^8 := ps.trans (Nat.le_self_pow (by decide) _)
  have left : 2^u - 1 + 1 ≤ 3*s := by omega
  have right : 3^v - 1 + 1 ≤ 3*s := by omega
  exact cap_cost (Nat.pow_pos (by omega)) (layer_cost hd left) (layer_cost hd right)

def load (r : ℕ) : ℕ := r * (2^r)^2
def cost (r : ℕ) : ℕ := 196 * r * 2^r

theorem price_scale {r : ℕ} (pr : 0 < r) :
    16 * (((2^r)^8)^(3*2^r))^8 ≤ 2^cost r := by
  calc
    _ = 2^4 * 2^(((r * 8) * (3 * 2^r)) * 8) := by
      rw [pow_mul 2 _ 8, pow_mul 2 _ (3*2^r), pow_mul 2 r 8, show (2:ℕ)^4 = 16 by decide]
    _ = 2^(4 + 192 * (r * 2^r)) := by
      rw [← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      have z : 0 < r * 2^r := Nat.mul_pos pr (Nat.pow_pos (by decide))
      unfold cost
      rw [Nat.mul_assoc 196]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Available.mono {I : Type*} [DecidableEq I] {a b : ℕ} (h : Available I a) (le : a ≤ b) :
    Available I b := by
  obtain ⟨n,m,x,y,z,t⟩ := h
  exact ⟨n,m,x,y,z.trans le,t⟩

theorem dyadic {r K : ℕ} (pr : 0 < r) (fit : K ≤ 2^load r) :
    Available (Fin K) (2^(2^cost r)) := by
  have ps : 2 ≤ 2^r := (Nat.pow_le_pow_right (n := 2) (by decide) pr : 2^1 ≤ 2^r)
  have a : 2^(r+1) = 2 * 2^r := pow_succ' 2 r
  obtain ⟨b,c⟩ := nearby_three ps
  obtain ⟨h,e,l,u⟩ := parameters ps a b c
  have room' := room (enough ps u)
  have size : K ≤ ((2^r)^8).choose h := by
    rw [load, pow_mul] at fit
    exact fit.trans ((Nat.pow_le_pow_right (by omega) l).trans room')
  exact (integer_designs _ _ e size).mono
    ((layer_scale ps a c).trans (Nat.pow_le_pow_right (by decide) (price_scale pr)))

end ThreeRead
