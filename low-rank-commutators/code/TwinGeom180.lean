/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import NoSingle179
public import Unit173

/-!
# Two sets of transient points and their cost under a real power
-/

@[expose] public section

noncomputable section

namespace Cerny180.Twin

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

variable {D : Q → ℝ} {S U V : Finset Q} {m d : ℕ} {F : (Q → ℝ) → Prop}

variable {Λ Y : Finset ℝ} {ρ η X C : ℝ} {g' : Q → ℝ}

open Cerny179.Priced
variable {a q : Q} {Y₀ : Finset Q} {z₀ : List A} {τ γ α R J W : ℝ} {l M₀ r₀ k : ℕ}

/-- Every noncyclic point projects either to the same cyclic label as i or
to the same cyclic label as all other noncyclic points. -/
def Paired (δ : A → Q → Q) (b : A) (i j : Q) :=
  ∀ z, ret (δ b) z ≠ z → ret (δ b) z = ret (δ b) i ∨ ret (δ b) z = j

def opposite (δ : A → Q → Q) (b : A) (i : Q) :=
  univ.filter fun z ↦ ret (δ b) z ≠ z ∧ ret (δ b) z ≠ ret (δ b) i

def basin (δ : A → Q → Q) (b : A) (i : Q) :=
  univ.filter fun z ↦ ret (δ b) z = ret (δ b) i

def sweep (_δ : A → Q → Q) (b : A) := List.replicate (Fintype.card Q) b

theorem basin_here (δ : A → Q → Q) (b : A) (i : Q) :
    i ∈ basin δ b i := mem_filter.mpr ⟨mem_univ _,rfl⟩

theorem Paired.other (a : Paired δ b i j) (hz : z ∈ opposite δ b i) :
    ret (δ b) z = j := by
  obtain ⟨x,y⟩ := (mem_filter.mp hz).2
  exact (a z x).resolve_left y

theorem Paired.signed (a : Paired δ b i j) (s : List A) (y : Q) :
    onSide (opposite δ b i) (tap (δ b) (atCut δ s y) 0) := by
  by_cases yes : run δ s j = y
  · left
    intro z hz
    simp only [tap,iterate_zero_apply,atCut,a.other hz]
    by_cases q : run δ s z = y <;> norm_num [yes,q]
  right
  intro z hz
  simp only [tap,iterate_zero_apply,atCut,a.other hz]
  by_cases q : run δ s z = y <;> norm_num [yes,q]

omit [DecidableEq Q] in
theorem swept (eq : ret (δ b) z = j) :
    run δ (sweep δ b) z = (δ b)^[Fintype.card Q] j := by
  rw [sweep,reps,← eq,ret_early]

theorem merged_cap (nn : 0 ≤ g) (cap : ∀ z, act δ (sweep δ b) g z ≤ X)
    (eq : ∀ z ∈ S, ret (δ b) z = j) : ∑ z ∈ S,g z ≤ X := by
  let y := (δ b)^[Fintype.card Q] j
  apply le_trans _ (cap y)
  rw [act_apply]
  have sub := sum_le_sum_of_subset_of_nonneg (f:=fun z ↦
    if run δ (sweep δ b) z = y then g z else 0) (subset_univ S) (fun z _ _ ↦ by
      split; exact nn z; exact le_rfl)
  exact le_trans (sum_le_sum fun z hz ↦ (ite_eq_left (swept (eq z hz))).ge) sub

theorem Paired.cost (a : Paired δ b i j) (S : Finset Q) :
    ((opposite δ b i ∩ S).card : ℝ) ≤ 1 + S.card - (go δ S (sweep δ b)).card := by
  have one : (go δ (opposite δ b i ∩ S) (sweep δ b)).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz x hx
    obtain ⟨p,m,rfl⟩ := mem_go.mp hz
    obtain ⟨q,n,rfl⟩ := mem_go.mp hx
    exact (swept (a.other (mem_inter.mp m).1)).trans (swept (a.other (mem_inter.mp n).1)).symm
  have t := Cerny173.restrict_lost δ S (opposite δ b i ∩ S) (sweep δ b)
  rw [inter_eq_left.mpr inter_subset_right,Cerny173.lost] at t
  have m := go_le δ S (sweep δ b)
  rw [le_sub_iff_add_le]
  exact_mod_cast (show #(opposite δ b i ∩ S) + #(go δ S (sweep δ b)) ≤ 1+S.card by omega)

#print axioms Paired.cost

end Cerny180.Twin
