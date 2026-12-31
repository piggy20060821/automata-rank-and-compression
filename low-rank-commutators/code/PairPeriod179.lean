/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import GapPair179

/-!
# Two individual cycle lengths replace any common period
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

def atTime (δ : A → Q → Q) (b : A) (g : Q → ℝ) (j : ℕ) (z : Q) :=
  act δ (List.replicate j b) g z

def projected (δ : A → Q → Q) (b : A) (g : Q → ℝ) (j : ℕ) (z : Q) :=
  virtualAt δ (ret (δ b)) g (List.replicate j b) z

theorem projected_late (δ : A → Q → Q) (b : A) (g : Q → ℝ) (z : Q)
    (j : ℕ) (late : Fintype.card Q ≤ j) :
    projected δ b g j z = atTime δ b g j z := by
  have h := tracks_late δ b [] z g j late
  rw [List.append_nil] at h
  simp only [projected,atTime,track,virtualAt,reps,run_nil] at h ⊢
  exact h

theorem common_lag (cyc : z ∈ periodicPts (δ b)) :
    ∃ r : ℕ, Fintype.card Q ≤ r ∧ r ≤ 2*Fintype.card Q ∧
      ∀ (j : ℕ) (g : Q → ℝ), atTime δ b g (r+j) z = projected δ b g j z := by
  let d := minimalPeriod (δ b) z
  let k := Fintype.card Q/d+1
  have pd : 0 < d := minimalPeriod_pos_of_mem_periodicPts cyc
  have ld : d ≤ Fintype.card Q :=
    (single_le_sum (s:=periods (δ b)) (f:=fun i ↦ i)
      (fun _ _ ↦ Nat.zero_le _) (mem_periods cyc)).trans (periods_sum _)
  have limits : Fintype.card Q ≤ d*k ∧ d*k ≤ 2*Fintype.card Q := by
    unfold k
    rw [Nat.mul_succ]
    have h := Nat.mod_add_div (Fintype.card Q) d
    have h' := Nat.mod_lt (Fintype.card Q) pd
    omega
  refine ⟨d*k,limits.1,limits.2,fun j g ↦ ?_⟩
  rw [← projected_late δ b g z _ (by omega)]
  have h : (∑ i, track δ b [] z g i (d*k+j)) = ∑ i, track δ b [] z g i j := by
    apply sum_congr rfl
    intro i _
    rcases tracks δ b [] z g i with zero|⟨m,hm,fixed⟩
    · rw [zero,zero]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have a : x = z := (mem_filter.mp hx).2.2
    subst x
    exact repeat_mul fixed _ _
  simp only [projected,track,virtualAt,reps,run_nil] at h ⊢
  exact h

def residual (δ : A → Q → Q) (b : A) (y z : Q) (m : ℕ) (i : Q) :=
  contrast δ b (List.replicate m b) y i - contrast δ b (List.replicate m b) z i

theorem residual_sum (δ : A → Q → Q) (b : A) (y z : Q) (m : ℕ) (g : Q → ℝ) :
    (∑ i, g i * residual δ b y z m i) =
      projected δ b g m y - atTime δ b g m y -
      (projected δ b g m z - atTime δ b g m z) := by
  simp only [residual,mul_sub,sum_sub_distrib,contrast_sum,projected,atTime]

theorem Balanced.residual_bound (h : Balanced δ f (L+5*Fintype.card Q) e y z)
    (cy : y ∈ periodicPts (δ b)) (cz : z ∈ periodicPts (δ b))
    (m : ℕ) (lm : m ≤ Fintype.card Q) (u : List A) (lu : u.length ≤ L) :
    |∑ i, act δ u f i * residual δ b y z m i| ≤ 4*e := by
  obtain ⟨r,pr,lr,fx⟩ := common_lag cy
  obtain ⟨s,ps,ls,fy⟩ := common_lag cz
  let g := act δ u f
  have bound (k : ℕ) (lk : k ≤ 5*Fintype.card Q) :
      -e ≤ atTime δ b g k y - atTime δ b g k z ∧
      atTime δ b g k y - atTime δ b g k z ≤ e := by
    have q := abs_le.mp (h (u++List.replicate k b)
      (by rw [List.length_append,List.length_replicate]; omega))
    rw [act_cat] at q
    exact q
  have ex : atTime δ b g (r+(s+m)) y = atTime δ b g (s+m) y := by
    rw [fx,projected_late _ _ _ _ _ (by omega)]
  have ey : atTime δ b g (r+(s+m)) z = atTime δ b g (r+m) z := by
    rw [Nat.add_left_comm,fy,projected_late _ _ _ _ _ (by omega)]
  have both := bound (r+(s+m)) (by omega)
  rw [ex,ey] at both
  have a := bound (r+m) (by omega)
  have c := bound (s+m) (by omega)
  rw [fx] at a
  rw [fy] at c
  change |∑ i, g i * residual δ b y z m i| ≤ 4*e
  rw [residual_sum,abs_le]
  constructor <;> linarith only [a,c,both,bound m (by omega)]

#print axioms Balanced.residual_bound

end Cerny179.Priced
