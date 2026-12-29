/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Eliminate113
public import Third113
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

/-!
# An explicit compress-with-another bound from the active endpoints and the shortest-pair count
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

def estimate (n : ℕ) : ℝ :=
  (n:ℝ) + n*(Real.sqrt (5*(n:ℝ)^2+8*n-20)-n)/4

theorem priced {d : ℕ} (cap : 2*m+d+1 ≤ n) :
    4*price n m + d*d ≤ (n-1)*(n-1) := by
  have one : 1 ≤ n := by omega
  have sm : d ≤ n-1-2*m := by omega
  have h := Nat.mul_le_mul sm sm
  let a := n-1-2*m
  have ha : n-1-m = m+a := by unfold a;omega
  have hn : n-1 = 2*m+a := by unfold a;omega
  unfold price
  rw [ha,hn]
  calc
    4 * (m*(m+a)) + d*d ≤ 4*(m*(m+a)) + a*a := Nat.add_le_add_left h _
    _ = _ := by ring

theorem minimum_price {d : ℕ} (sz : 2 ≤ n) (cap : 2*m+d+1 ≤ n) :
    ((min (n+n*d/2) (2*((n-1)+price n m)+(n-1)) : ℕ) : ℝ) ≤ estimate n := by
  let t := min (n+n*d/2) (2*((n-1)+price n m)+(n-1))
  have f : 2*t ≤ 2*n + n*d := by unfold t;omega
  have b : 2*t + d*d + 5 ≤ n*n+4*n := by
    have z := priced cap
    have c : (n-1)*(n-1) + 2*n = n*n+1 := by
      obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
      rw [e,show 1+x-1=x by omega]
      ring
    unfold t
    omega
  have fa : 2*(t:ℝ) ≤ 2*n+(n:ℝ)*d := by exact_mod_cast f
  have ba : 2*(t:ℝ) + (d:ℝ)*d + 5 ≤ (n:ℝ)*n+4*n := by exact_mod_cast b
  have sn : (2:ℝ) ≤ n := by exact_mod_cast sz
  let D := Real.sqrt (5*(n:ℝ)^2 + 8*n - 20)
  have a : D^2 = 5*(n:ℝ)^2 + 8*n - 20 := Real.sq_sqrt (by nlinarith)
  have z : 0 ≤ D := Real.sqrt_nonneg _
  change (t:ℝ) ≤ (n:ℝ)+n*(D-n)/4
  by_cases small : 2*(d:ℝ) ≤ D-n
  · linarith only [fa,mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ n by positivity)]
  have q : D-n ≤ 2*(d:ℝ) := by linarith
  have j : 0 ≤ D-n := by nlinarith
  linarith only [ba,a,mul_self_le_mul_self j q]

theorem parameter_bound (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) (defn : Fintype.card Q = n) :
    ∃ d m : ℕ, (∀ w : List A, w.length ≤ n-1 → n ≤ (out δ w).card + d) ∧
      (∃ w : List A, w.length ≤ n-1 ∧ (out δ w).card+d=n) ∧
      m=(n-d-1)/2 ∧ Catch δ p (min (n+n*d/2) (2*((n-1)+price n m)+(n-1))) := by
  subst n
  obtain ⟨d,h,ex,_⟩ := two_bounds sc sz small p rfl
  refine ⟨d,_,h,ex,rfl,?_⟩
  obtain ⟨w,dw,l⟩ := ex
  obtain ⟨y,no,q,_,e⟩ := basic_catch sz p small
  have c : Catch δ p (Fintype.card Q+Fintype.card Q*d/2) :=
    cwa sc h ⟨y,no,q,e⟩
  have r := rank_bound (m:=(Fintype.card Q-d-1)/2) sc sz small p rfl w (by omega)
  rw [min_def]
  split
  · exact c
  · exact r.extend (by omega)

theorem collision_bound (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (p : Q) :
    ∃ y, y ≠ p ∧ ∃ w : List A, (w.length:ℝ) ≤ estimate (Fintype.card Q) ∧
      run δ w p = run δ w y := by
  obtain ⟨d,m,_,⟨z,_,l⟩,e,y,no,w,dw,u⟩ := parameter_bound sc sz small p rfl
  have a := free_count δ p z
  exact ⟨y,no,w,(Nat.cast_le.mpr dw).trans (minimum_price (m:=m) (d:=d) sz (by omega)),u⟩

#print axioms parameter_bound
#print axioms collision_bound

end Cerny113

