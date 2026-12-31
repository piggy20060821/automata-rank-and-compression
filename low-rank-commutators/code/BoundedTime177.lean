/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import LocalUniform177
public import BoundedWaves177

/-!
# Subcubic attainment for actions with boundedly many points outside each cyclic part
-/

@[expose] public section

noncomputable section

namespace Cerny177

open Finset Cerny104 Cerny105 Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y : Q} {u v w z p : List A} {P : Finset Q} {S : Finset (List A)} {π : List A → ℝ}
    {a b c e k n s t x α β γ ρ ε τ L M B D : ℝ} {f g : Q → ℝ}

namespace Quiet

open Cerny177.Short Cerny110

universe uA
variable {K H : ℕ} {T : ℝ}

/-- It suffices to estimate the first step that destroys an occupied
fibre on prepending letters of z. -/
theorem by_letters (work : ∀ (b : A), b ∈ z →
    ∀ {v t : List A} {y : Q} {f : Q → ℝ} {β ε x : ℝ},
      0 ≤ f → 0 ≤ β → β*Fintype.card Q ≤ mass f → 0 < ε →
      Waves.Silent δ v y f x (1-1/(2*H*Fintype.card Q:ℝ)) ε →
      (∃ i, run δ (t++v) i = y) → (∀ i, run δ ([b]++t++v) i ≠ y) →
      β^2 ≤ T*(Fintype.card Q:ℝ)*ε^2) : Detect H T δ z := by
  intro v y f β ε x nn bp mb ep hit miss quiet
  obtain ⟨i,_,hi⟩ := mem_go.mp hit
  have dark (i : Q) : run δ (z++v) i ≠ y :=
    fun eq ↦ miss (mem_go.mpr ⟨i,mem_univ _,eq⟩)
  clear miss
  induction z with
  | nil => exact (dark i hi).elim
  | cons b t ih =>
    by_cases h : ∃ i, run δ (t++v) i = y
    · exact work b (by simp) nn bp mb ep quiet h dark
    exact ih (fun a ha ↦ work a (List.mem_cons_of_mem _ ha)) (fun z eq ↦ h ⟨z,eq⟩)

def constant (K H : ℕ) : ℝ := 32*(Waves.loss K:ℝ)*H + 1

theorem small_detection (kh : 1 ≤ K) (big : 4*K ≤ H) (sc : TransitiveAction δ)
    (np : 0 < Fintype.card Q) (hz : ThinWord K Q A δ z) :
    Detect H (constant K H) δ z := by
  apply by_letters
  intro b hb v t y f β ε x nn bp mb _ quiet live dark
  obtain ⟨D,dk,hd⟩ := hz b hb
  have b := Waves.single_scale sc nn bp mb quiet live dark dk hd rfl np kh big
  apply b.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
    (sq_nonneg _)

/-- All letters outside z are arbitrary. -/
theorem thin_connected (kh : 1 ≤ K) : Uniform (ThinWord.{uQ,uA} K) := by
  have tp : 0 < constant K (4*K) := by unfold constant; positivity
  exact uniform_detection (show 1 ≤ 4*K by omega) tp
    (fun _ _ h sc ↦ small_detection kh le_rfl sc Fintype.card_pos h)

theorem thin_time (kh : 1 ≤ K) : Entire (ThinWord.{uQ,uA} K) :=
  all_components (thin_connected kh) (restricted_thin K)

theorem thin_reset {a : ℕ} (kh : 1 ≤ K) (pa : 1 ≤ a) :
    ∃ N : ℕ, ∀ {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] (δ : A → Q → Q),
      (∀ b, Small δ K b) → N ≤ Fintype.card Q →
        (∃ z, (out δ z).card = 1) → ∃ u, (out δ u).card = 1 ∧ a*u.length < (Fintype.card Q)^3 := by
  obtain ⟨M,hit⟩ := thin_time.{uQ,uA} kh a pa
  refine ⟨max 1 M,?_⟩
  rintro Q A _ _ δ all big ⟨z,small⟩
  obtain ⟨pn,mm⟩ := max_le_iff.mp big
  obtain ⟨u,sz,price⟩ := hit δ z (fun b _ ↦ all b) mm
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pn
  have ne : 0 < (out δ u).card := card_pos.mpr ⟨_,run_mem (mem_univ i) δ u⟩
  exact ⟨u,by omega,price⟩

#print axioms thin_time
#print axioms thin_reset

end Quiet

end Cerny177
