/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Delivery184
public import Guarded174

/-!
# Consequences on whole images and arbitrary later words
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}

omit [Fintype Q] in
theorem Flat.charge (h : Flat δ R a θ) (S : Finset Q) (v : List A) :
    a * (sources δ R v S).card ≤ S.card + θ * v.length := by
  obtain ⟨_, _, p, Y, hp, _, marg, st⟩ := h
  have t := st.charge hp R S v
  rw [sum_congr rfl (g:=fun _ ↦ a) (fun x hx ↦ marg x (mem_sources.mp hx).1),
    sum_const,nsmul_eq_mul,mul_comm] at t
  exact t

omit [Fintype Q] in
theorem Flat.isolated (h : Flat δ R a θ) (ht : 0 ≤ θ) (ha : 0 ≤ a)
    (full : k ≤ fibre δ R u x)
    (cheap : 1+θ*((u.length : ℝ)+T) < ((k:ℝ)+1)*a)
    {y : Q} (hy : y ∈ go δ R u) (ne : x ≠ y) : ¬ MeetBy δ T x y := by
  obtain ⟨_, _, p, Y, hp, _, marg, st⟩ := h
  exact st.isolation hp ht (fun i hi ↦ (marg i hi).ge) ha full cheap hy ne

omit [Fintype Q] in
theorem Flat.odd (h : Flat δ R a θ) (ht : 0 ≤ θ)
    (small : (2*(j:ℝ)+1)*(1-2*a+2*θ*T) < 1) :
    Girth (Edge δ R T) j := by
  obtain ⟨_, _, p, Y, hp, _, marg, st⟩ := h
  exact st.girth hp ht (fun i hi ↦ (marg i hi).ge) small

omit [Fintype Q] in
theorem pair_lower (hp : Law p) (Y : I → Finset Q) (x y : Q) :
    hit p Y x + hit p Y y - 1 ≤ both p Y x y := by
  have e (i : I) : ones (Y i) x + ones (Y i) y - 1 ≤ ones (Y i) x * ones (Y i) y := by
    unfold ones
    split <;> split <;> norm_num
  have m := hp.mono e
  rw [avg_sub,avg_add,hp.constant] at m
  exact m

omit [Fintype Q] in
theorem Flat.majority (h : Flat δ R a θ) (ht : 0 ≤ θ) (u : List A) :
    (2*a-1) * lost δ u R ≤ θ * u.length := by
  obtain ⟨_, _, p, Y, hp, _, marg, st⟩ := h
  have h' (d : ℝ) (dc : d < 2*a-1) : d * lost δ u R ≤ θ * u.length := by
    have joint : Together p Y d R := by
      intro x hx y hy _
      have z := pair_lower hp Y x y
      rw [marg x hx, marg y hy] at z
      exact dc.trans_le (by linarith)
    have q := joint.lower hp δ u
    apply le_trans q
    apply le_trans _ (st u)
    exact hp.mono fun i ↦ lost_mono δ u inter_subset_right
  by_cases j : 0 < lost δ u R
  · rw [← le_div_iff₀ j]
    by_contra! b
    obtain ⟨z,hz,hz'⟩ := exists_between b
    exact hz.not_ge ((le_div_iff₀ j).mpr (h' z hz'))
  have e : 0 ≤ lost δ u R := sub_nonneg.mpr (Nat.cast_le.mpr (go_le ..))
  rw [le_antisymm (le_of_not_gt j) e, mul_zero]
  positivity

end Fill

end Cerny184
