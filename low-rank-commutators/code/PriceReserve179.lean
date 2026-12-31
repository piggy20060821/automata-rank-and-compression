/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceApex179

/-!
# A single short prefix with a nearly maximal atom for all subsequent tests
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

/-- The remaining budget includes routing and the observations after a specified image. -/
structure Reserve (δ : A → Q → Q) (v p : List A) (f : Q → ℝ) (Y : Finset Q)
    (H : ℕ) (T ε X η : ℝ) : Prop where
  nn : 0 ≤ f
  high : Plateau δ f p (3*H) X η
  size : Fintype.card Q ≤ H
  room : (p.length:ℝ) + 10*H ≤ T
  tol : ε^2*T ≤ η^2
  pos : 0 < η
  read : ∀ y ∈ Y, Accurate δ v y f T ε

theorem reserve_exists (sc : TransitiveAction δ) (nn : 0 ≤ f)
    (cap : mass f ≤ Fintype.card Q) (np : 0 < Fintype.card Q)
    (large : Fintype.card Q ≤ 4*l*Y.card) (live : ∀ y ∈ Y, y ∈ out δ v)
    (valid : ∀ y ∈ Y, Accurate δ v y f T ε) (mf : β * Fintype.card Q ≤ mass f)
    (tol : ε^2*T ≤ η^2) (ep : 0 < η)
    (steps : 4*(l:ℝ)+η < β + (J:ℝ)*η)
    (size : Fintype.card Q ≤ H) (len : (3*(J:ℝ)+13)*H ≤ T) :
    ∃ (p : List A) (X : ℝ), β ≤ X ∧ Reserve δ v p f Y H T ε X η := by
  obtain ⟨y,hy,cy⟩ := small_column δ v nn cap np large
  obtain ⟨u,hu,hit⟩ := route sc nn mf y
  have price (w : List A) (lw : w.length ≤ u.length+J*(3*H)) :
      (w.length:ℝ) ≤ H+J*(3*(H:ℝ)) := by
    exact_mod_cast lw.trans (Nat.add_le_add_right (hu.trans size) _)
  have bound (w : List A) (lw : w.length ≤ u.length+J*(3*H)) (i : Q) :
      act δ w f i ≤ 4*(l:ℝ)+η := by
    have cp : lengthCost w + Fintype.card Q ≤ T := by
      have pn : 1 ≤ (H:ℝ) := by exact_mod_cast (np.trans_le size)
      unfold lengthCost
      linarith only [len,price w lw,pn,Nat.cast_le (α:=ℝ) |>.mpr size]
    exact ((valid y hy).bound sc nn (live y hy) cp tol ep.le i).trans (add_le_add_left cy _)
  obtain ⟨p,X,pay,floor,top⟩ := plateau hit steps bound
  refine ⟨p,X,floor,nn,top,size,?_,tol,ep,valid⟩
  linarith only [price p pay,len, Nat.cast_nonneg H (α:=ℝ)]

def Bank (l H : ℕ) (η : ℝ) (δ : A → Q → Q) (z : List A) : Prop :=
  ∃ (v p : List A) (f : Q → ℝ) (Y : Finset Q) (T ε X : ℝ),
    Fintype.card Q ≤ 4*l*Y.card ∧ (∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v)) ∧
    1/(2*l:ℝ) ≤ X ∧ Reserve δ v p f Y H T ε X η

theorem Profile.bank (s : Profile l 1 c δ z) (sc : TransitiveAction δ)
    (np : 0 < Fintype.card Q) (ep : 0 < η)
    (steps : 4*(l:ℝ)+η < 1/(2*l:ℝ) + (J:ℝ)*η)
    (size : Fintype.card Q ≤ H)
    (length : (3*(J:ℝ)+13)*H ≤ min c (η^2)*(Fintype.card Q:ℝ)^2) :
    Bank l H η δ z := by
  obtain ⟨f,v,ε,Y,nn,mf,cap,_,small,large,ok⟩ := s
  let n := (Fintype.card Q:ℝ)
  let T := min c (η^2)*n^2
  have bound : ε^2*T ≤ η^2 := by
    calc
      _ ≤ ε^2*(η^2*n^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (min_le_right ..) (sq_nonneg n)) (sq_nonneg _)
      _ = η^2*(n^2*ε^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg η) small.le
  have short (y) (hy : y ∈ Y) : Accurate δ v y f T ε :=
    fun u hu ↦ (ok y hy).2.2 u (hu.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
      (sq_nonneg n)))
  obtain ⟨p,X,low,win⟩ := reserve_exists sc nn cap np large (fun y h ↦ (ok y h).1)
    short mf bound ep steps size length
  exact ⟨v,p,f,Y,T,ε,X,large,fun y h ↦ ⟨(ok y h).1,(ok y h).2.1⟩,low,win⟩

#print axioms Profile.bank

end Priced

end Cerny179
