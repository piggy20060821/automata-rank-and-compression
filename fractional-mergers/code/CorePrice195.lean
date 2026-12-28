/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Quote195
public import Laws174

/-!
# Exact aggregate loss on the labels of high occupancy
-/

@[expose] public section

noncomputable section

namespace Cerny195

open Finset Cerny104 Cerny105 Cerny137
open scoped Classical

namespace Play

universe uQ uA uI uJ
variable {Q : Type uQ} {A : Type uA} {I : Type uI} {J : Type uJ}
    [DecidableEq Q] [Fintype I] [Fintype J]
    {δ : A → Q → Q} {u v w a : List A} {P R S T : Finset Q} {x y : Q}
    {γ t b c h : ℝ} {p : I → ℝ} {Y : I → Finset Q} {W : I → List A}

open Cerny149 Cerny174.Events

theorem local_fibre (law : Law p) (hn : 0 ≤ h)
    (lo : ∀ x ∈ S, 1-h ≤ hit p Y x) (mem : y ∈ go δ S a) :
    (1-2*h) * ((fibre δ S a y : ℝ)-1) ≤
    (∑ x ∈ S.filter (fun x ↦ run δ a x = y), hit p Y x) -
        hit p (fun i ↦ go δ (S ∩ Y i) a) y := by
  let D := S.filter (fun x ↦ run δ a x = y)
  have big : 1 ≤ D.card := by
    obtain ⟨x,m,l⟩ := mem_go.mp mem
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨m,l⟩⟩
  change (1-2*h) * ((D.card:ℝ)-1) ≤ (∑ x ∈ D, hit p Y x) - _
  rcases eq_or_lt_of_le big with e|e
  · rw [← e,Nat.cast_one,sub_self,mul_zero,sub_nonneg,sum_hit]
    unfold hit
    refine law.mono (fun i ↦ ?_)
    unfold ones
    split
    next l =>
      obtain ⟨x,m,r⟩ := mem_go.mp l
      obtain ⟨xS,xY⟩ := mem_inter.mp m
      have ne : (D ∩ Y i).Nonempty := ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨xS,r⟩,xY⟩⟩
      exact_mod_cast card_pos.mpr ne
    exact Nat.cast_nonneg _
  have l := sum_le_sum (s:=D) (f:=fun _ ↦ 1-h) (g:=hit p Y)
    (fun x hx ↦ lo x (mem_filter.mp hx).1)
  have r : 2 ≤ (D.card:ℝ) := by exact_mod_cast Nat.succ_le_of_lt e
  rw [sum_const,nsmul_eq_mul] at l
  linarith only [l,hit_le_one law (fun i ↦ go δ (S ∩ Y i) a) y,
    mul_le_mul_of_nonneg_left r hn]

theorem stable_mass (law : Law p) (hn : 0 ≤ h) (st : Stable δ p Y γ)
    (lo : ∀ x ∈ S, 1-h ≤ hit p Y x) (a : List A) :
    (1-2*h) * shrink δ S a ≤ γ*a.length := by
  have f := sum_le_sum (s:=go δ S a) (fun y hy ↦ local_fibre law hn lo hy)
  have k := f.trans (st.losses law S a)
  have eq : Cerny149.sources δ S a (go δ S a) = S :=
    filter_true_of_mem (fun x hx ↦ run_mem hx ..)
  rw [← mul_sum,sum_sub_distrib,fibre_sum,eq,sum_const,nsmul_eq_mul,mul_one] at k
  exact k

#print axioms stable_mass

end Play

end Cerny195
