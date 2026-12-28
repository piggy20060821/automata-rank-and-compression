/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Opposite174
public import Patch174

/-!
# Two sets with a common lower bound on pairwise intersections
-/

@[expose] public section

noncomputable section

namespace Cerny174

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny167 Cerny169
open Cerny174.Events
open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [DecidableEq Q] {δ : A → Q → Q}
    {P X R S C D U V : Finset Q} {x y z : Q} {p u v w : List A} {n k h j L B T e : ℕ}
    {ρ γ θ ε a b η α : ℝ} {I : Type*} [Fintype I] {π : I → ℝ} {W : I → List A}
    {Y : I → Finset Q} {f : Q → ℝ}

/-- No merger deadline enters this symmetric graph. -/
def Rare (π : I → ℝ) (Y : I → Finset Q) (S : Finset Q) (η : ℝ) (x y : Q) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ both π Y x y ≤ η

theorem Rare.symm : Reversible (Rare π Y S η) := by
  rintro x y ⟨hx,hy,ne,le⟩
  refine ⟨hy,hx,ne.symm,?_⟩
  simpa only [both,mul_comm] using le

theorem Rare.girth (hp : Law π) (lo : ∀ x ∈ S, a ≤ hit π Y x)
    (small : (2*(h:ℝ)+1)*(1-2*a+2*η) < 1) : Girth (Rare π Y S η) h := by
  intro x d len odd path
  have he (y z : Q) (hy : Rare π Y S η y z) :
      avg π (fun i ↦ error (Y i) 1 y z) ≤ 1-2*a+2*η := by
    rw [error_one hp]
    linarith only [lo y hy.1,lo z hy.2.1,hy.2.2.2]
  have q := path_error hp he path
  have one (i : I) : error (Y i) d x x = 1 := by
    have h₀ : ¬ d%2 = 0 := by omega
    by_cases hx : x ∈ Y i <;> norm_num [error,ones,hx,h₀]
  simp only [one,hp.constant] at q
  by_cases pos : 0 ≤ 1-2*a+2*η
  · have m : (d:ℝ) ≤ 2*h+1 := by exact_mod_cast len
    exact not_le.mpr small (q.trans (mul_le_mul_of_nonneg_right m pos))
  linarith only [q,mul_nonpos_of_nonneg_of_nonpos
    (show (0:ℝ) ≤ d by positivity) (le_of_not_ge pos)]

def Together (π : I → ℝ) (Y : I → Finset Q) (η : ℝ) (S : Finset Q) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → η < both π Y x y

theorem together_of_quiet (hu : U ⊆ S) (qu : Quiet (Rare π Y S η) U) :
    Together π Y η U := by
  intro x hx y hy ne
  exact lt_of_not_ge fun bad => qu hx hy ⟨hu hx,hu hy,ne,bad⟩

theorem two_together (hp : Law π) (lo : ∀ x ∈ S, a ≤ hit π Y x)
    (small : (2*(h:ℝ)+1)*(1-2*a+2*η) < 1) (ha : 0 ≤ α) (hn : α^h*S.card < 1)
    (hw : ∀ x ∈ S, 0 ≤ f x) :
    ∃ U V : Finset Q, U ⊆ S ∧ V ⊆ S ∧ Disjoint U V ∧ Together π Y η U ∧
      Together π Y η V ∧ α*(∑ y ∈ S, f y) ≤ (∑ y ∈ U, f y) + ∑ y ∈ V, f y := by
  obtain ⟨U,V,hu,hv,d,qu,qv,m⟩ := bipartite_mass Rare.symm (Rare.girth hp lo small) ha hn hw
  exact ⟨U,V,hu,hv,d,together_of_quiet hu qu,together_of_quiet hv qv,m⟩

end Cerny174
