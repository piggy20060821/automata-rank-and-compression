/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import AllTap179

/-!
# The full active set on a layer and its one-step growth bound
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

def field (δ : A → Q → Q) (b : A) (v : List A) (Y₀ : Finset Q) (m : ℕ) :=
  univ.filter fun i ↦ ∃ y ∈ Y₀, ∃ t : List A, tap (δ b) (atCut δ (t++v) y) m i ≠ 0

theorem field_end (δ : A → Q → Q) (b : A) (v : List A) (Y₀ : Finset Q) :
    field δ b v Y₀ (Fintype.card Q) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨i,hi⟩
  obtain ⟨y,_,t,no⟩ := (mem_filter.mp hi).2
  exact no (by rw [tap,ret_early,sub_self])

theorem field_step : i ∈ field δ b v Y₀ (m+1) ↔ δ b i ∈ field δ b v Y₀ m := by
  have eq (D : Q → ℝ) : tap (δ b) D (m+1) i = tap (δ b) D m (δ b i) := by
    unfold tap
    rw [iterate_succ_apply,iterate_succ_apply]
    have q : δ b (ret (δ b) i) = ret (δ b) (δ b i) := ret_comm _ 1 _
    rw [q]
  simp only [field,mem_filter,mem_univ,true_and,eq]

theorem field_fewer (δ : A → Q → Q) (b : A) (v : List A) (Y₀ : Finset Q) (m : ℕ) :
    field δ b v Y₀ (m+1) ⊆ field δ b v Y₀ m := by
  intro i hi
  obtain ⟨y,hy,t,ne⟩ := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,y,hy,b::t,?_⟩
  have eq : tap (δ b) (atCut δ ((b::t)++v) y) m i =
      tap (δ b) (atCut δ (t++v) y) (m+1) i := by
    simp only [tap,atCut,List.cons_append,run_cons,iterate_succ_apply']
    rfl
  rwa [eq]

theorem field_size (v : List A) (Y₀ : Finset Q) (m : ℕ)
    (defect : Fintype.card Q ≤ (out δ [b]).card + d) :
    (field δ b v Y₀ m).card ≤ (field δ b v Y₀ (m+1)).card+d := by
  have sub : field δ b v Y₀ m ⊆
      (field δ b v Y₀ (m+1)).image (δ b) ∪ (univ \ out δ [b]) := by
    intro i hi
    by_cases present : i ∈ out δ [b]
    · obtain ⟨z,_,rfl⟩ := mem_go.mp present
      exact mem_union_left _ (mem_image.mpr ⟨z,field_step.mpr hi,rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,present⟩)
  apply (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le ?_))
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  omega

theorem field_earlier (v : List A) (Y₀ : Finset Q) (m k : ℕ)
    (defect : Fintype.card Q ≤ (out δ [b]).card + d) :
    (field δ b v Y₀ m).card ≤ (field δ b v Y₀ (m+k)).card+k*d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := field_size v Y₀ (m+k) defect
    rw [Nat.succ_mul,← Nat.add_assoc m k 1]
    omega

theorem field_outside (no : i ∉ field δ b v Y₀ m)
    (hy : y ∈ Y₀) (t : List A) :
    tap (δ b) (atCut δ (t++v) y) m i = 0 :=
  by_contra fun bad ↦ no (mem_filter.mpr ⟨mem_univ _,y,hy,t,bad⟩)

#print axioms field_step
#print axioms field_earlier

end Cerny179.Priced
