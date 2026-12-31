/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FocusedLP179

/-!
# A common exact packing for every small signed test at a true cut
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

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

variable {Y₀ : Finset Q}

structure Precision (d : ℕ) (Λ : Finset ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1
  all : ∀ m ≤ d, Precise m (palette Λ) ρ

theorem precision (d : ℕ) (Λ : Finset ℝ) : ∃ ρ : ℝ, Precision d Λ ρ := by
  obtain ⟨ρ,h,l,r⟩ := precise_le d (palette Λ)
  exact ⟨ρ,h,l,r⟩

omit [DecidableEq Q] in
theorem Corrected.reading_zero (a : Corrected (palette Λ) ρ S (fun z ↦ g z/X) g')
    (px : 0 < X) (color : ∀ z ∈ S, D z ∈ Λ)
    (support : ∀ z ∉ S, g z = 0 ∨ D z = 0)
    (h : |reading g D| ≤ ρ*X) : reading g' D = 0 := by
  refine a.equal (by simp [palette]) ?_ ?_ ?_
  · intro i hi
    exact mem_union_left _ (mem_union_right _ (color i hi))
  · intro i hi
    exact mem_union_right _ (mem_image_of_mem _ (color i hi))
  have eq : (∑ i ∈ S, g i * D i) = reading g D := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    rcases support i hi with a|a <;> simp [a]
  rw [rescale,eq,abs_div,abs_of_pos px,div_le_iff₀ px]
  exact h

/-- On a bounded part of a real image containing the mark, one common
packing satisfies every eligible equality. Tests can be chosen afterwards. -/
theorem Reserve.packing (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (lw : w.length ≤ H) (hi : i ∈ S)
    (live : S ⊆ out δ w) (few : S.card ≤ d) (r : Precision d Λ ρ)
    (px : 0 < X) (pay : η ≤ ρ*X) :
    ∃ g', Packed δ S i H g' ∧
      ∀ D : Q → ℝ, (∀ z ∈ S, D z ∈ Λ) → (∀ z ∈ out δ w, z ∉ S → D z = 0) →
        QuietRow δ f (p.length+2*H) (ρ*X) D → reading g' D = 0 := by
  obtain ⟨u,lu,raw⟩ := s.focus sc lw (live hi)
  obtain ⟨g',pack,ok⟩ := raw.correct hi (r.all _ few) px r.pos r.small pay
  refine ⟨g',pack,fun D color supp h ↦ ok.reading_zero px color ?_ (h u lu)⟩
  intro z hz
  by_cases m : z ∈ out δ w
  · exact Or.inr (supp _ m hz)
  exact Or.inl (raw.supp _ m)

def differences (Λ : Finset ℝ) := (Λ ×ˢ Λ).image (fun yz ↦ yz.1-yz.2)

/-- Apply the common packing to all projected signed discrepancies
supported on S at the selected cut. The letters and lags can vary. -/
theorem Reserve.matrix (s : Reserve δ v p f Y₀ H T ε X η)
    (sc : TransitiveAction δ) (lw : w.length ≤ H) (hi : i ∈ S)
    (live : S ⊆ out δ w) (few : S.card ≤ d) (r : Precision d (differences Λ) ρ)
    (px : 0 < X) (pay : η ≤ ρ*X) :
    ∃ g', Packed δ S i H g' ∧
      ∀ (b : A) (m K : ℕ) (D : Q → ℝ) (e : ℝ), m ≤ Fintype.card Q →
      (∀ z, D z ∈ Λ) → (visiblePeriods (δ b) D).card ≤ K →
      QuietRow δ f (p.length+2*H+(2*K+2)*Fintype.card Q) e D →
      2^(K+1)*e ≤ ρ*X →
      (∀ z ∈ out δ w, z ∉ S → tap (δ b) D m z = 0) →
        reading g' (tap (δ b) D m) = 0 := by
  obtain ⟨g',pack,ok⟩ := s.packing sc lw hi live few r px pay
  refine ⟨g',pack,?_⟩
  intro b m K D e lm color small quiet tiny supp
  apply ok _ _ supp
  · exact fun u hu ↦ (quiet.tap small m lm u hu).trans tiny
  intro z _
  exact mem_image.mpr ⟨(D ((δ b)^[m] (ret (δ b) z)),D ((δ b)^[m] z)),
    mem_product.mpr ⟨color _,color _⟩,rfl⟩

#print axioms precision
#print axioms Reserve.packing
#print axioms Reserve.matrix

end Cerny179.Priced
