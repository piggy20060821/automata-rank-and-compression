/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import TwinCeiling180
public import UniformShort177

/-!
# From a target word to a terminal-dependent two-representative test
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

def Admits (δ : A → Q → Q) (z : List A) (K : ℕ) :=
  ∀ (v : List A) (y : Q), y ∈ out δ v → y ∉ out δ (z++v) →
  ∃ (b : A) (i j : Q), Deleted δ b v y i j ∧ Frequencies δ b K v y

def TwinLetters (δ : A → Q → Q) (z : List A) (K : ℕ) :=
  ∀ b ∈ z, (periods (δ b)).card ≤ K ∧ ∀ i ∉ out δ [b], ∃ j, Paired δ b i j

theorem deletion_in (yes : y ∈ out δ v) (no : y ∉ out δ (z₀++v)) :
    ∃ b ∈ z₀, ∃ (t : List A) (i : Q), run δ (t++v) i = y ∧
      ∀ q, run δ ([b]++t++v) q ≠ y := by
  induction z₀ with
  | nil => exact (no yes).elim
  | cons b z ih =>
    by_cases a : y ∈ out δ (z++v)
    · obtain ⟨i,_,hit⟩ := mem_go.mp a
      exact ⟨b,List.mem_cons_self,z,i,hit,fun q eq ↦ no (mem_go.mpr ⟨q,mem_univ _,eq⟩)⟩
    obtain ⟨d,mem,t,i,hit,gone⟩ := ih a
    exact ⟨d,List.mem_cons_of_mem _ mem,t,i,hit,gone⟩

theorem TwinLetters.admits (h : TwinLetters δ z₀ K) : Admits δ z₀ K := by
  intro v y yes no
  obtain ⟨b,hb,t,i,hit,dark⟩ := deletion_in yes no
  have miss : i ∉ out δ [b] := by
    intro a
    obtain ⟨q,_,rfl⟩ := mem_go.mp a
    exact dark q hit
  obtain ⟨width,pair⟩ := h _ hb
  obtain ⟨j,key⟩ := pair _ miss
  refine ⟨b,i,j,⟨key,t,hit,?_⟩,bounded_frequencies width v y⟩
  intro z hz
  obtain ⟨q,_,hq⟩ := (bijOn_periodicPts (δ b)).surjOn hz
  rw [← hq]
  exact dark q

theorem budget {n i a : ℕ} (pn : 0 < n) (tp : 0 < τ)
    (deposit : 256*(l:ℝ)*L ≤ i*τ) (short : i*a ≤ n^3) :
    256*(l:ℝ)*(0+(L:ℝ)/(n:ℝ)^2*a) ≤ n*τ := by
  have h := mul_le_mul_of_nonneg_right deposit (Nat.cast_nonneg (α:=ℝ) a)
  have pay : (i:ℝ)*a ≤ (n:ℝ)^3 := by exact_mod_cast short
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr pn
  rw [zero_add]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right pay tp.le]

#print axioms TwinLetters.admits
#print axioms budget

end Cerny180.Twin
