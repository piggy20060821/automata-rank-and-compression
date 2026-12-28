/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Guard167
public import Tests149

/-!
# Signed cancellation in batches separated by actual inputs
-/

@[expose] public section

noncomputable section

namespace Cerny167

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny110 Cerny123 Cerny137 Cerny149
variable {f b f' b' : Q → ℝ} {γ ε ρ : ℝ}
    {I Z : Type*} [Fintype I] [Fintype Z] {π : I → ℝ} {σ : Z → ℝ}
    {W : I → List A} {V : Z → List A}

variable {C₀ C₁ C₂ : List A → Prop}

/-- A batch pays for at least k elementary cancellations, unless fewer are needed. -/
def Batch (δ : A → Q → Q) (f b : Q → ℝ) (γ : ℝ) (k : ℕ) (C : List A → Prop) : Prop :=
  ∃ (I : Type uQ) (_ : Fintype I) (π : I → ℝ) (W : I → List A) (f' b' : Q → ℝ),
    Law π ∧ (∀ i, C (W i)) ∧ 0 ≤ f' ∧ 0 ≤ b' ∧
    mass f' - mass b' = mass f - mass b ∧
    (mass b' ≤ γ ∨ mass b' + k*(γ/2) ≤ mass b) ∧ b' - f' = mean δ π W (b - f)

theorem Batch.force (δ : A → Q → Q) (hf : 0 ≤ f) (hb : 0 ≤ b) (a : C₀ w)
    (zero : mass b ≤ γ ∨ k = 0) : Batch δ f b γ k C₀ := by
  let o := (none : Option Q)
  refine ⟨Option Q,inferInstance,point o,fun _ ↦ w,act δ w f,act δ w b,
    point_law o,fun _ ↦ a,act_nonneg _ _ hf,act_nonneg _ _ hb,?_,?_,?_⟩
  · rw [mass_act,mass_act]
  · rw [mass_act]
    rcases zero with e|rfl
    · exact Or.inl e
    · exact Or.inr (by simp)
  · funext x
    rw [← map_sub]
    exact ((point_law o).constant _).symm

theorem Batch.seq (a : Batch δ f b γ j C₀) (pg : 0 < γ)
    (next : ∀ f' b' : Q → ℝ, 0 ≤ f' → 0 ≤ b' →
      mass f' - mass b' = mass f - mass b → Batch δ f' b' γ k C₁)
    (join : ∀ u v, C₀ u → C₁ v → C₂ (u++v)) :
    Batch δ f b γ (j+k) C₂ := by
  obtain ⟨I,_,π,W,f₁,b₁,hπ,c,hf,hb,d,t,u⟩ := a
  obtain ⟨Z,_,σ,V,f₂,b₂,hσ,c',hf',hb',d',t',u'⟩ := next f₁ b₁ hf hb d
  refine ⟨I×Z,inferInstance,product π σ,fun i ↦ W i.1 ++ V i.2,f₂,b₂,
    product_law hπ hσ,fun i ↦ join _ _ (c _) (c' _),hf',hb',d'.trans d,?_,?_⟩
  · rcases t' with h|h
    · exact Or.inl h
    rcases t with g|g
    · left
      have pos : 0 ≤ (k:ℝ)*(γ/2) := by positivity
      linarith
    · right
      rw [Nat.cast_add,add_mul]
      linarith
  · rw [mean_concat,← u,u']

theorem Batch.one [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hb : 0 ≤ b) (pg : 0 < γ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ mass f - mass b) :
    Batch δ f b γ 1 (fun w ↦ w.length ≤ Fintype.card Q-1) := by
  by_cases h : mass b ≤ γ
  · exact Batch.force δ hf hb (w:=[]) (Nat.zero_le _) (Or.inl h)
  obtain ⟨W,f',b',c,x,y,z,t,u⟩ := cancel_block sc hf hb pg gap (le_of_not_ge h)
  exact ⟨Option Q,inferInstance,weights γ b,W,f',b',weights_law pg hb,c,x,y,z,
    Or.inr (by simpa using t),u⟩

theorem Batch.loose [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hb : 0 ≤ b) (pg : 0 < γ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ mass f - mass b) (k : ℕ) :
    Batch δ f b γ k (fun w ↦ w.length ≤ k*(Fintype.card Q-1)) := by
  induction k generalizing f b with
  | zero => exact Batch.force δ hf hb (w:=[]) (Nat.zero_le _) (Or.inr rfl)
  | succ k ih =>
    exact (ih hf hb gap).seq pg
      (fun f' b' a c d ↦ Batch.one sc a c pg (gap.trans d.ge))
      (fun u v a c ↦ by rw [List.length_append,Nat.succ_mul]; exact Nat.add_le_add a c)

theorem Batch.guarded [Nonempty Q] (sc : TransitiveAction δ)
    (hf : 0 ≤ f) (hb : 0 ≤ b) (pg : 0 < γ)
    (gap : (Fintype.card Q:ℝ)*γ ≤ mass f - mass b)
    (fit : j*(Fintype.card Q-1) + p.length ≤ B) (k : ℕ) :
    Batch δ f b γ (k*j) (Guard p B k) := by
  induction k generalizing f b with
  | zero => exact Batch.force δ hf hb Guard.nil (Or.inr (Nat.zero_mul _))
  | succ k ih =>
    have stage (f' b' : Q → ℝ) (a : 0 ≤ f') (c : 0 ≤ b')
        (d : mass f' - mass b' = mass f - mass b) : Batch δ f' b' γ j (Guard p B 1) := by
      have l := Batch.loose sc a c pg (gap.trans d.ge) j
      have step := l.seq (k:=0) (C₁:=fun w ↦ w = p) (C₂:=Guard p B 1) pg
        (fun _ _ r s _ ↦ Batch.force δ r s rfl (Or.inr rfl))
        (fun u v cost eq ↦ by
          subst v
          exact Guard.single (by rw [List.length_append]; omega))
      exact step
    rw [Nat.succ_mul]
    exact (ih hf hb gap).seq pg stage (fun _ _ a b ↦ a.cat b)

#print axioms Batch.guarded

end Cerny167
