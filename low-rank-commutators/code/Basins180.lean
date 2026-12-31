/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Frame180

/-!
# Count nonperiodic states remaining on any routed copy of the selected image
-/

@[expose] public section

noncomputable section

namespace Cerny180

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny124 Cerny149 Cerny174.Events
open Cerny175.Grid Cerny176.Design Cerny177 Cerny177.Quiet
open scoped Classical
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D T : ℝ} {f g : Q → ℝ}
open Cerny177.Waves Cerny177.Short
namespace Bridge
variable {i j k l h m H J K L N D₀ : ℕ} {R r : List A}

open Function

def transient (g : Q → Q) (P : Finset Q) :=
  P.filter fun x ↦ x ∉ periodicPts g

def bases (g : Q → Q) :=
  (transient g univ).image (ret g)

theorem cover (δ : A → Q → Q) (b : A) (P : Finset Q) :
    (go δ P (List.replicate (Fintype.card Q) b)).card +
      (transient (δ b) P).card ≤ P.card + (bases (δ b)).card := by
  let C := transient (δ b) P
  let E := List.replicate (Fintype.card Q) b
  have sub : go δ P E ⊆ go δ (P \ C) E ∪ go δ (bases (δ b)) E := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
    by_cases q : x ∈ C
    · have hx : ret (δ b) x ∈ bases (δ b) := mem_image.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2⟩,rfl⟩
      exact mem_union_right _ (mem_go.mpr ⟨_,hx,by simp only [E,reps,ret_early]⟩)
    exact mem_union_left _ (mem_go.mpr ⟨x,mem_sdiff.mpr ⟨hx,q⟩,rfl⟩)
  have bound := (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (go_le ..) (go_le ..)))
  have part : (P \ C).card + C.card = P.card := card_sdiff_add_card_eq_card
    (filter_subset _ _)
  change (go δ P E).card + C.card ≤ _
  omega

theorem survivors (np : 0 < Fintype.card Q)
    (all : ∀ w : List A, Fintype.card Q*(out δ R).card ≤
      Fintype.card Q*(out δ (R++w)).card + i*w.length)
    (b : A) (cb : (bases (δ b)).card ≤ k)
    (lr : r.length ≤ Fintype.card Q) :
    (transient (δ b) (out δ (R++r))).card ≤ k+2*i := by
  have a := cover δ b (out δ (R++r))
  rw [← out_append,List.append_assoc] at a
  have ca : (out δ (R++r)).card ≤ (out δ R).card := by
    rw [out_append];exact go_le ..
  have h := controls np all (u := r++List.replicate (Fintype.card Q) b) (k := 2)
    (by rw [List.length_append,List.length_replicate];omega)
  omega

/-- Only representatives receiving a transient input are counted. The other
periodic points may be arbitrarily numerous. -/
def Bounded (δ : A → Q → Q) (z : List A) (k : ℕ) :=
  ∀ b ∈ z, (periods (δ b)).card ≤ k ∧ (bases (δ b)).card ≤ k

theorem common_frame (np : 0 < Fintype.card Q) (cl : Bounded δ z k)
    (pos : 0 < D₀) :
    ∃ (i : ℕ) (R : List A), 1 ≤ i ∧ i ≤ 2^D₀ ∧ D₀*i*R.length ≤ 2*(Fintype.card Q)^2 ∧
      ∀ b ∈ z, ∀ r : List A, r.length ≤ Fintype.card Q →
        ((out δ (R++r)).filter fun x ↦ x ∉ periodicPts (δ b)).card ≤ k+2*i := by
  obtain ⟨i,R,lo,hi,len,all⟩ := select δ D₀ pos
  exact ⟨i,R,lo,hi,len,fun b hb _ hr ↦ survivors np all b (cl b hb).2 hr⟩

#print axioms common_frame

end Bridge

end Cerny180
