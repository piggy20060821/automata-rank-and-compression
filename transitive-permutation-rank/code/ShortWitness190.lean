/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Contrast190

/-!
# Testing many disappearing fibres by a signed comparison on just one
-/

@[expose] public section

noncomputable section

namespace Cerny190

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Waves Cerny177.Quiet Cerny177.Short
open scoped Classical

namespace SignalTest

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q]
    {δ : A → Q → Q} {x y : Q} {u v w z : List A} {F : Finset Q}
    {I : Type} [Fintype I] {t : I → List A} {a : I → ℝ}
    {q s f : Q → ℝ} {b e r β C B : ℝ} {L H K l n : ℕ}

def Tests (δ : A → Q → Q) (z : List A) (K H : ℕ) (C : ℝ) : Prop :=
  ∀ (v : List A) (Y : Finset Q), Fintype.card Q ≤ K*Y.card →
    (∀ y ∈ Y, y ∈ out δ v ∧ y ∉ out δ (z++v)) →
    ∃ y ∈ Y, Exposes δ (H*Fintype.card Q) C (fibre δ v y)

variable {D : ClassTest.{uQ,uA}}

/-- One comparison in each dense collection is sufficient. -/
theorem many (m : ∀ K : ℕ, 1 ≤ K → ∃ (H N : ℕ) (C : ℝ), 0 < C ∧
    ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (δ : A → Q → Q) (z : List A), D Q A δ z → TransitiveAction δ →
        N ≤ Fintype.card Q → Tests δ z K H C) :
    Uniform D := by
  by_contra bad
  obtain ⟨l,p,h⟩ := obstruction bad
  obtain ⟨H,N,T,tp,test⟩ := m (4*l) (by omega)
  have lp : 0 < (l:ℝ) := by exact_mod_cast p
  let E := (1/(2*l:ℝ))^2 / (16*T)
  have ep : 0 < E := by unfold E; positivity
  obtain ⟨Q,A,_,_,_,δ,z,ok,sc,_,size,f,v,ε,Y,nn,floor,_,price,large,live⟩ :=
    h (H+1) E (by omega) ep N
  obtain ⟨y,hy,signal⟩ := test δ z ok sc size v Y large
    (fun y hy ↦ ⟨(live y hy).1,(live y hy).2.1⟩)
  have q := signal.price sc nn (by positivity) floor (live y hy).2.2
  have pay := mul_lt_mul_of_pos_left price (show 0 < 16*T by positivity)
  unfold E at pay
  rw [mul_div_cancel₀ _ (by positivity)] at pay
  rw [mul_assoc (16*T)] at q
  exact (q.trans_lt pay).false

def Avoids (δ : A → Q → Q) (F : Finset Q) (z : List A) :=
  ∀ x, run δ z x ∉ F

/-- Constants can depend on the size of the test, independently of the action. -/
theorem bounded (m : ∀ K : ℕ, 1 ≤ K → ∃ (H N : ℕ) (C : ℝ), 0 < C ∧
    ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (δ : A → Q → Q) (z : List A), D Q A δ z → TransitiveAction δ →
        N ≤ Fintype.card Q → ∀ F : Finset Q, F.Nonempty → F.card ≤ K →
          Avoids δ F z → Exposes δ (H*Fintype.card Q) C F) :
    Uniform D := by
  apply many
  intro K k
  obtain ⟨H,N,T,tp,m⟩ := m K k
  refine ⟨H,N,T,tp,?_⟩
  intro Q A _ _ _ δ z ok sc size v Y den loss
  obtain ⟨y,hy,cheap⟩ := small δ v den Fintype.card_pos
  refine ⟨y,hy,m δ z ok sc size _ ?_ cheap ?_⟩
  · obtain ⟨x,_,q⟩ := mem_go.mp (loss y hy).1
    exact ⟨x,mem_fibre.mpr q⟩
  · intro x hx
    apply (loss y hy).2
    exact mem_go.mpr ⟨x,mem_univ _,by
      rw [run_cat,Function.comp_apply]
      exact mem_fibre.mp hx⟩

#print axioms many
#print axioms bounded

end SignalTest

end Cerny190
