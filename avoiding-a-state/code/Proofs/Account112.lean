/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# A logarithmic potential for two independent word lengths
-/

@[expose] public section

noncomputable section

namespace Cerny112

def value (d z : ℝ) : ℝ := z - d*(Real.log (d+z) - Real.log d)

variable {d x y b : ℝ}

/-- A supporting line, obtained solely from log(u) ≤ u−1. -/
theorem tangent (pos : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y-x)*x ≤ (value d y - value d x)*(d+x) := by
  have a : 0 < d+x := by linarith
  have c : 0 < d+y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos c a)
  rw [Real.log_div c.ne' a.ne'] at h
  have e : (Real.log (d+y)-Real.log (d+x)+1)*(d+x) ≤ d+y :=
    (le_div_iff₀ a).mp (by linarith)
  unfold value
  linarith only [mul_le_mul_of_nonneg_left e pos.le]

theorem increasing (pos : 0 < d) (hx : 0 ≤ x) (xy : x ≤ y) :
    value d x ≤ value d y := by
  have c := tangent pos hx (hx.trans xy)
  have w := (mul_nonneg (sub_nonneg.mpr xy) hx).trans c
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left w (by linarith))

theorem start (pos : 0 < d) (hx : 0 ≤ x) : 0 ≤ value d x := by
  simpa [value] using increasing pos (le_refl (0:ℝ)) hx

theorem at_cap (pos : 0 < d) :
    value d d = d*(1-Real.log 2) := by
  unfold value
  rw [show d+d = 2*d by ring,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) pos.ne']
  ring

/-- At the terminal count, subtract unused time on the other word. -/
theorem excess_bound (pos : 0 < d) (hb : 0 ≤ b) (bb : b*b ≤ 4*d) :
    2*value d (d+b) - b ≤ 2*d*(1-Real.log 2)+2 := by
  have c := tangent (x:=d+b) (y:=d) pos (by linarith) pos.le
  rw [at_cap pos] at c
  apply le_of_mul_le_mul_right _ (show 0 < d+(d+b) by linarith)
  linarith only [c,bb,hb]

def tally (N j b : ℕ) : ℝ := value ((N:ℝ)*N) ((N:ℝ)*j+b)
def budget (N : ℕ) : ℝ := 2*(N:ℝ)*N*(1-Real.log 2)+N+2

variable {N j k u v t : ℕ}

theorem tally_zero (p : 0 < N) (j : ℕ) : 0 ≤ tally N j 0 := by
  apply start <;> positivity

theorem carry (p : 0 < N) (h : u ≤ N+v) :
    tally N j u ≤ tally N (j+1) v := by
  have c : (u:ℝ) ≤ N+(v:ℝ) := by exact_mod_cast h
  apply increasing
  · positivity
  · positivity
  · push_cast
    linarith only [c]

theorem tick (p : 0 < N) (j u : ℕ) :
    tally N j u + j ≤ tally N (j+1) (u+j) := by
  have a : 0 < (N:ℝ) * N := by positivity
  have c := tangent (x:=(N:ℝ)*j+u) (y:=(N:ℝ)*(j+1)+(u+j)) a
    (by positivity) (by positivity)
  unfold tally
  push_cast
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)*N+(N*j+u : ℝ) by positivity)
  linarith only [c,show (0:ℝ) ≤ N*(u:ℝ) by positivity]

theorem close (p : 0 < N) (hb : v+u=t) (cap : u ≤ 2*N)
    (ok : (t:ℝ) ≤ tally N N u) :
    ((v+N+t:ℕ):ℝ) ≤ budget N := by
  have c : (u:ℝ) ≤ 2*N := by exact_mod_cast cap
  have r : (v:ℝ)+u=t := by exact_mod_cast hb
  have b : (u:ℝ)*u ≤ 4*((N:ℝ)*N) := by
    linarith only [mul_self_le_mul_self (by positivity) c]
  have e := excess_bound (d:=(N:ℝ)*N) (by positivity) (by positivity) b
  unfold tally at ok
  unfold budget
  push_cast
  linarith only [r,ok,e]

end Cerny112

