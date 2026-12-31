/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkRows179

/-!
# An affine marker row before the terminal is chosen
-/

@[expose] public section

noncomputable section

namespace Cerny179.Mark

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p z : List A} {P : Finset Q} {f g : Q → ℝ} {S : Finset (List A)} {π : List A → ℝ}
    {c x d b r g₀ a k κ s B D E L M V γ ε τ ρ : ℝ} {j n l m H : ℕ}

variable {μ : Law A}

def excess (t : ℝ) := max t 0
def lack (t : ℝ) := max (-t) 0

theorem excess_nn (t : ℝ) : 0 ≤ excess t := le_max_right .. 
theorem lack_nn (t : ℝ) : 0 ≤ lack t := le_max_right ..

theorem signed_parts (t : ℝ) : excess t - lack t = t := by
  unfold excess lack
  rcases le_total 0 t with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  ring

def bad (t : ℝ) : ℝ := if t = 0 then 0 else 1

def misses (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y : Q) :=
  μ fun u ↦ bad (error δ (u++v) (ones P) y)

def reading (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y x : Q) :
    Reading :=
  ⟨raw δ P μ x,tagged δ P μ v y excess x,tagged δ P μ v y lack x,misses δ P μ v y⟩

/-- The constant coordinate is separated from ordinary state coordinates. -/
def coeff (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (x : Q) : Option Q → ℝ
  | none => -(held δ P μ x)/raw δ P μ x
  | some z => μ (fun u ↦ ones (go δ P u) x * act δ u (ones P) z) / raw δ P μ x

def query (δ : A → Q → Q) (v : List A) (y : Q) : Option Q → ℝ
  | none => 1
  | some z => if run δ v z = y then 1 else 0

theorem tag_identity (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y x : Q) :
    tagged δ P μ v y excess x - tagged δ P μ v y lack x =
    -held δ P μ x + ∑ z, if run δ v z = y then
         μ (fun u ↦ ones (go δ P u) x * act δ u (ones P) z) else 0 := by
  let f := fun u : List A ↦ ones (go δ P u) x • act δ u (ones P)
  have a : μ (fun u ↦ act δ v (f u) y) =
      ∑ z, if run δ v z = y then μ (fun u ↦ ones (go δ P u) x * act δ u (ones P) z)
           else 0 := by
    rw [eval_act,act_apply]
    rfl
  rw [← a,tagged,tagged,held,neg_add_eq_sub,← eval_sub,← eval_sub]
  apply congrArg μ
  ext u
  rw [← mul_sub,signed_parts,error,act_cat]
  simp only [f,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem read_coeff (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (v : List A) (y x : Q) :
    query δ v y ⬝ᵥ coeff δ P μ x = (reading δ P μ v y x).signed := by
  rw [dotProduct,Fintype.sum_option]
  simp only [query,coeff,one_mul,Reading.signed,Reading.pos,Reading.neg,reading]
  rw [← sub_div,tag_identity,add_div,sum_div]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : run δ v z = y <;> simp [h]

#print axioms read_coeff

end Cerny179.Mark
