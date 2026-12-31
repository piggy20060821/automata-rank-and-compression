/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PriceProjection179

/-!
# Removing obstructions by different real images before merging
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

open Cerny178 Cerny178.Peak

/-- Only one point must be dealt with at a time. Each set is allowed
its own actual preliminary image and its own true merging words. -/
def Peel (δ : A → Q → Q) (K H : ℕ) (P : Finset Q) :=
  ∀ D : Finset Q, D ⊆ P → D.Nonempty → ∃ (w : List A) (i : Q),
    w.length ≤ H ∧ i ∈ D ∩ out δ w ∧ Joins δ K H (D ∩ out δ w) i

def roots (δ : A → Q → Q) (b : A) (h : ℕ) :=
  univ.filter fun i ↦ run δ (List.replicate h b) i ∈ layer δ b h

def Frequencies (δ : A → Q → Q) (b : A) (K : ℕ) (v : List A) (y : Q) :=
  ∀ t : List A, t.length ≤ 2*Fintype.card Q → (active δ b (t++v) y).card ≤ K

theorem bounded_frequencies (a : (periods (δ b₀)).card ≤ K) (v : List A) (y : Q) :
    Frequencies δ b₀ K v y :=
  fun t _ ↦ (card_le_card (active_subset δ b₀ (t++v) y)).trans a

theorem Reserve.stable (s : Reserve δ v p f Y H T ε X η) (sc : TransitiveAction δ)
    (hy : y ∈ Y) (cap : (2*K+5)*Fintype.card Q ≤ H)
    (few : Frequencies δ b₀ K v y)
    (peel : Peel δ K H (roots δ b₀ h)) (tiny : (2^(K+1)+(K:ℝ))*η < X) :
    Stable δ b₀ v y h := by
  intro i hi z
  by_contra diff
  obtain ⟨a,la,gap,_,inside⟩ := layer_gap b₀ h i hi z diff
  have sub : changed δ b₀ a v y ⊆ roots δ b₀ h :=
    fun _ hq ↦ mem_filter.mpr ⟨mem_univ _,inside _ hq⟩
  obtain ⟨w,q,lw,hq,join⟩ := peel _ sub (changed_ne gap)
  obtain ⟨m,hit⟩ := mem_inter.mp hq
  exact tiny.not_ge (s.project sc hy la cap (few a la) lw hit m join)

theorem Peel.extend (a : Peel δ K H P) (le : H ≤ m) : Peel δ K m P := by
  intro D sub ne
  obtain ⟨w,i,lw,hi,j⟩ := a D sub ne
  exact ⟨w,i,lw.trans le,hi,j.extend le⟩

theorem Peel.of_layer (a : ∀ i ∈ layer δ b₀ h, Joins δ K d (layer δ b₀ h) i)
    (le : h+d ≤ H) : Peel δ K H (roots δ b₀ h) := by
  intro D sub ne
  obtain ⟨i,hi⟩ := ne
  have hit : i ∈ out δ ([] : List A) := mem_go.mpr ⟨i,mem_univ _,rfl⟩
  have inl (j) (hj : j ∈ D) := (mem_filter.mp (sub hj)).2
  refine ⟨[],i,Nat.zero_le _,mem_inter.mpr ⟨hi,hit⟩,?_⟩
  exact ((a _ (inl i hi)).pull (t := List.replicate h b₀) (D := D ∩ out δ []) (i := i)
    (fun j m ↦ inl j (mem_inter.mp m).1)).extend (by simpa)

#print axioms Reserve.stable
#print axioms Peel.of_layer

end Priced

end Cerny179
