/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import MarkLinks179
public import MarkWitness179

/-!
# A price-independent menu of genuine marked and reference actions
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

abbrev Probe (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (S : Finset (List A)) (ρ : ℝ) :=
  {i : (↥S) × Q // ρ ≤ raw δ P (post μ i.1.val) i.2}

def firstWord (i : Probe δ P μ S ρ) : List A := i.val.1.val
def mark (i : Probe δ P μ S ρ) : Q := i.val.2

/-- The same design applies at any chosen terminal, after the basic scalar screening. -/
structure Joint (δ : A → Q → Q) (P : Finset Q) (μ : Law A) (S : Finset (List A))
    (ρ : ℝ) (b : Q → List A) (π : Probe δ P μ S ρ → ℝ) : Prop where
  mem : ∀ x, b x ∈ S
  nn : 0 ≤ π
  tot : ∑ i, π i ≤ 1
  detect : ∀ (v : List A) (y : Q) (α β : Q → ℝ) (t ε τ r : ℝ),
    0 < τ → 0 ≤ r → 8 ≤ r*ρ*τ → 16*ε ≤ ρ*τ → t ≤ ε →
    0 ≤ ε → 2*ε ≤ 1 → 8*ε ≤ ρ^2 →
    (∀ x, 0 ≤ α x ∧ α x ≤ 1) → (∀ x, 0 ≤ β x ∧ β x ≤ 1) →
    (∀ a ∈ S, error δ v (raw δ P (post μ a)) y ≤ 2*ε) →
    (∀ x, misses δ P (post μ (b x)) v y ≤ ρ^2/4) →
    (∃ a ∈ S, 2*ρ*(fibre δ v y).card < misses δ P (post μ a) v y +
      error δ v (held δ P (post μ a)) y) →
    ρ^3 ≤ 64*((Fintype.card Q:ℝ)+1)*τ * ∑ i, π i*
      ((reading δ P (post μ (firstWord i)) v y (mark i)).fee τ (α (mark i)) (β (mark i)) r t +
       (reading δ P (post μ (b (mark i))) v y (mark i)).fee τ (α (mark i)) (β (mark i)) r t)

theorem joint (δ : A → Q → Q) (P : Finset Q) (h : Prob μ) (ne : S.Nonempty)
    (rp : 0 < ρ) : ∃ b π, Joint δ P μ S ρ b π := by
  have chooseRef (x : Q) : ∃ b ∈ S, ∀ a ∈ S, ρ ≤ raw δ P (post μ a) x →
      ρ ≤ raw δ P (post μ b) x := by
    by_cases hit : ∃ a ∈ S, ρ ≤ raw δ P (post μ a) x
    · obtain ⟨b,m,f⟩ := hit
      exact ⟨b,m,fun _ _ _ ↦ f⟩
    obtain ⟨b,m⟩ := ne
    exact ⟨b,m,fun a n q ↦ (hit ⟨a,n,q⟩).elim⟩
  choose b mem ok using chooseRef
  let I := Probe δ P μ S ρ
  let lhs := fun i : I ↦ post μ (firstWord i)
  let rhs := fun i : I ↦ post μ (b (mark i))
  let rows := fun i : I ↦ coeff δ P (lhs i) (mark i) - coeff δ P (rhs i) (mark i)
  obtain ⟨π,nn,tot,bound⟩ := marker_design rows
  refine ⟨b,π,mem,nn,tot,?_⟩
  intro v y α β t ε τ r tp rl cap e tc el eu es ha hb near refs loss
  have reflo (i : I) : ρ ≤ raw δ P (rhs i) (mark i) :=
    ok (mark i) (firstWord i) i.val.1.property i.property
  apply bound (query δ v y)
    (fun i ↦ reading δ P (lhs i) v y (mark i))
    (fun i ↦ reading δ P (rhs i) v y (mark i))
    (fun i ↦ α (mark i)) (fun i ↦ β (mark i)) t ε τ ρ r rp tp rl cap e tc
  · intro i
    exact read_valid (h.post _) i.property el eu (near _ i.val.1.property)
  · intro i
    exact read_valid (h.post _) (reflo i) el eu (near _ (mem (mark i)))
  · exact fun i ↦ ha _
  · exact fun i ↦ hb _
  · intro i
    simp only [rows,dotProduct_sub,read_coeff]
  · obtain ⟨a,m,l⟩ := loss
    obtain ⟨x,rx,large⟩ := witness (h.post a) rp ((near a m).trans eu) l
    let i : I := ⟨(⟨a,m⟩,x),rx⟩
    have small := reference_low (h.post (b x)) (reflo i) rp es (near _ (mem x)) (refs x)
    change (reading δ P (post μ (b x)) v y x).signed ≤ ρ/2 at small
    refine ⟨i,le_trans ?_ (le_abs_self _)⟩
    change ρ/2 ≤ (reading δ P (post μ a) v y x).signed -
      (reading δ P (post μ (b x)) v y x).signed
    linarith only [large,small]

#print axioms joint

end Cerny179.Mark
