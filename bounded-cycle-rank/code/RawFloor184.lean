/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Flat184

/-!
# Using multiplicities to pay for distinct physical arrivals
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

theorem arrival (hp : Law p) (δ : A → Q → Q) (X : Finset Q) (W : I → List A) :
    hit p (fun i ↦ go δ X (W i)) ≤ mean δ p W (ones X) := by
  intro y
  apply hp.mono
  intro i
  by_cases h : y ∈ go δ X (W i)
  · obtain ⟨x,hx,e⟩ := mem_go.mp h
    rw [ones, ite_eq_left h]
    apply le_trans _ (one_source (ones_nonneg X) e)
    simp [ones,hx]
  · rw [ones, ite_eq_right h]
    exact act_nonneg _ _ (ones_nonneg X) _

theorem from_raw (hp : Law p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ θ) (hg : 0 ≤ γ) (hard : Cerny174.Events.Hard δ X γ)
    (cov : a • ones R ≤ mean δ p W (ones X))
    (time : avg p (fun i ↦ ((W i).length:ℝ)) ≤ B) :
    ∃ v : List A, (θ-γ)*v.length ≤ γ*B ∧ Flat δ (go δ R v) a θ := by
  let Z (i : I) := go δ X (W i)
  have b : mass (profile p Z R a) ≤ (X.card:ℝ) := by
    apply le_trans (b:=mass (mean δ p W (ones X)))
    · exact sum_le_sum fun x _ ↦ max_le (arrival hp δ X W x) (cov x)
    · rw [mean_mass hp, mass_ones]
  apply complete (Y:=Z) hp ha ha' ht
  intro t
  have h : (X.card:ℝ) - avg p (fun i ↦ ((go δ (Z i) t).card:ℝ))
      ≤ γ * (avg p (fun i ↦ ((W i).length:ℝ)) + t.length) := by
    have q := hp.mono
      (r:=fun i ↦ (X.card:ℝ) - (go δ X (W i ++ t)).card)
      (s:=fun i ↦ γ * ((W i ++ t).length:ℝ)) (fun i ↦ hard (W i ++ t))
    simp only [go_append, avg_sub, hp.constant, List.length_append,
      Nat.cast_add, avg_mul, avg_add] at q
    exact q
  linarith [mul_le_mul_of_nonneg_left time hg]

theorem mean_div (b : ℝ) (p : I → ℝ) (δ : A → Q → Q) (W : I → List A)
    (f : Q → ℝ) (x : Q) :
    mean δ (fun i ↦ p i/b) W f x = mean δ p W f x / b := by
  simp only [mean, avg, sum_div]
  apply sum_congr rfl
  intro i _
  ring

theorem from_bill (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 ≤ θ) (hg : 0 ≤ γ)
    (hard : Cerny174.Events.Hard δ X γ) (cov : ones R ≤ g)
    (rn : R.Nonempty) (bb : Shade.Bill δ (ones X) L b g) (price : a*b ≤ 1) :
    ∃ v : List A, (θ-γ)*v.length ≤ γ*L ∧ Flat δ (go δ R v) a θ := by
  obtain ⟨U, _, π, V, hπ, cost, len, rfl⟩ := bb
  let c := ∑ i, π i
  have pc : 0 < c := by
    by_contra! e
    have z (i : U) : π i = 0 := by
      have l : π i ≤ c := single_le_sum (f:=π) (fun j _ ↦ hπ j) (mem_univ i)
      exact le_antisymm (l.trans e) (hπ i)
    obtain ⟨x,hx⟩ := rn
    have h := cov x
    norm_num [ones,hx,mean,avg,z] at h
  let q (i : U) := π i / c
  have hq : Law q := by
    refine ⟨fun i ↦ div_nonneg (hπ i) pc.le, ?_⟩
    simp only [q, ← sum_div]
    exact div_self pc.ne'
  refine from_raw (W:=V) hq ha.le ha' ht hg hard ?_ ?_
  · intro x
    rw [Pi.smul_apply, smul_eq_mul, mean_div]
    apply (le_div_iff₀ pc).mpr
    apply le_trans _ (cov x)
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (ones_nonneg R x)
      ((mul_le_mul_of_nonneg_left cost ha.le).trans price)
  · exact (hq.mono (s:=fun _ ↦ (L:ℝ)) fun i ↦ Nat.cast_le.mpr (len i)).trans (hq.constant _).le

end Fill

end Cerny184
