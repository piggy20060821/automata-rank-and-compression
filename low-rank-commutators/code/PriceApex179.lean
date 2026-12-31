/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceSample179
public import Exposure177

/-!
# A bounded coordinate gives a common upper bound after an actual prefix
-/

@[expose] public section

noncomputable section

namespace Cerny179

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves
variable {i j z₀ : Q} {b₀ : A} {Y D₀ : Finset Q} {η X R : ℝ} {l m h k₀ d r H J K : ℕ}

namespace Priced

theorem push_atom (nn : 0 ≤ f) (hit : run δ u i = j) : f i ≤ act δ u f j := by
  rw [act_apply]
  have t := single_le_sum (s := univ) (f := fun z ↦ if run δ u z = j then f z else 0)
    (fun z _ ↦ by split; exact nn z; exact le_rfl) (mem_univ i)
  rwa [ite_eq_left hit] at t

theorem small_column (δ : A → Q → Q) (v : List A) (nn : 0 ≤ f)
    (cap : mass f ≤ Fintype.card Q) (np : 0 < Fintype.card Q)
    (large : Fintype.card Q ≤ 4*l*Y.card) :
    ∃ y ∈ Y, act δ v f y ≤ 4*(l:ℝ) := by
  have yp : Y.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by
    rw [h,Nat.mul_zero] at large;omega)
  by_contra! none
  have a := sum_lt_sum_of_nonempty yp none
  have b : ∑ y ∈ Y, act δ v f y ≤ mass f := by
    calc
      _ ≤ ∑ y : Q, act δ v f y := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) fun z _ _ ↦ act_nonneg δ v nn z
      _ = _ := mass_act δ v f
  rw [sum_const,nsmul_eq_mul] at a
  have le : (Fintype.card Q:ℝ) ≤ 4*(l:ℝ)*Y.card := by exact_mod_cast large
  linarith only [a,b,le,cap]

theorem Accurate.bound (a : Accurate δ v y f T ε) (sc : TransitiveAction δ)
    (nn : 0 ≤ f) (live : y ∈ out δ v)
    (cheap : lengthCost u + Fintype.card Q ≤ T) (tol : ε^2*T ≤ η^2) (ep : 0 ≤ η)
    (i : Q) : act δ u f i ≤ act δ v f y + η := by
  obtain ⟨z,_,hz⟩ := mem_go.mp live
  obtain ⟨w,len,go⟩ := sc.short i z
  have cp : lengthCost (u++w) ≤ T := by
    unfold lengthCost at cheap ⊢
    rw [List.length_append,Nat.cast_add]
    have e : (w.length:ℝ) ≤ Fintype.card Q := by exact_mod_cast (show w.length ≤ Fintype.card Q by omega)
    linarith only [e,cheap]
  have h : run δ (w++v) i = y := by rw [run_cat,Function.comp_apply,go,hz]
  have le := push_atom (act_nonneg δ u nn) h
  rw [← act_cat, ← List.append_assoc] at le
  have abs := le_of_sq_le_sq ((a _ cp).trans ((mul_le_mul_of_nonneg_left cp
    (sq_nonneg _)).trans tol)) ep
  linarith only [le,abs]

/-- The total time is paid before using the common bound. -/
def Plateau (δ : A → Q → Q) (f : Q → ℝ) (p : List A) (H : ℕ) (X η : ℝ) :=
  (∃ i, X ≤ act δ p f i) ∧
  ∀ w : List A, w.length ≤ H → ∀ i, act δ (p++w) f i ≤ X+η

theorem plateau (hi : β ≤ act δ u f i)
    (steps : R < β + (J:ℝ)*η)
    (cap : ∀ w : List A, w.length ≤ u.length+J*H → ∀ j, act δ w f j ≤ R) :
    ∃ (p : List A) (X : ℝ), p.length ≤ u.length+J*H ∧ β ≤ X ∧ Plateau δ f p H X η := by
  have pe : 0 < η := by
    by_contra! ne
    have up := cap u (by omega) i
    linarith only [steps,hi,up,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg J : 0 ≤ (J:ℝ)) ne]
  by_contra! fail
  have progress (j : ℕ) (hj : j ≤ J) :
      ∃ w : List A, ∃ z, w.length ≤ u.length+j*H ∧ β + (j:ℝ)*η ≤ act δ w f z := by
    induction j with
    | zero => exact ⟨u,i,by simp,by simpa using hi⟩
    | succ j ih =>
      obtain ⟨w,z,c,v⟩ := ih (by omega)
      have lt : w.length ≤ u.length+J*H := c.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      have fx : ¬ Plateau δ f w H (act δ w f z) η :=
        fail w _ lt ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ j*η)).trans v)
      have alt : ¬ ∀ q : List A, q.length ≤ H → ∀ r, act δ (w++q) f r ≤ act δ w f z+η :=
        fun a ↦ fx ⟨⟨z,le_rfl⟩,a⟩
      push Not at alt
      obtain ⟨q,len,r,cr⟩ := alt
      refine ⟨w++q,r,?_,?_⟩
      · rw [List.length_append,Nat.succ_mul]
        omega
      · rw [Nat.cast_succ]
        linarith only [v,cr]
  obtain ⟨w,z,c,v⟩ := progress J le_rfl
  exact (not_le.mpr steps) (v.trans (cap w c z))

#print axioms plateau

end Priced

end Cerny179
