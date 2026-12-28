/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Tree153

/-!
# A single list of test monomials from shortest witnesses
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


/-- A physical test restricted to a fixed root through a specified map g. -/
def traceSet (R : Finset Q) (g : Q → Q) (C : Finset Q) :=
  R.filter fun x ↦ g x ∈ C

omit [Fintype Q] in
@[simp] theorem mem_traceSet : x ∈ traceSet R g C ↔ x ∈ R ∧ g x ∈ C :=
  mem_filter

omit [Fintype Q] in
theorem traceSet_sub : traceSet R g C ⊆ R := filter_subset ..

omit [Fintype Q] in
theorem lift_image (s : X ⊆ R) :
    X.image g ⊆ C ↔ X ⊆ traceSet R g C := by
  exact ⟨fun h x m ↦ mem_traceSet.mpr ⟨s m,h (mem_image_of_mem _ m)⟩,
    fun h ↦ image_subset_iff.mpr fun _ j ↦ (mem_traceSet.mp (h j)).2⟩

structure Probes (δ : A → Q → Q) (S F : Finset Q) (H d : ℕ)
    (L₀ : Finset Q → Finset Q → Finset Q) : Prop where
  size : ∀ E P, (L₀ E P).card ≤ d
  get : ∀ ⦃h C⦄, h ≤ H → Seen δ S h C → ∀ E,
    ∃ C', Seen δ S h C' ∧ C' ∩ E = C ∩ E ∧ C' ∩ F = L₀ E (C ∩ E)

theorem probes (b : ∀ ⦃C⦄, Seen δ S H C → (C ∩ F).card ≤ d) :
    ∃ L₀, Probes δ S F H d L₀ := by
  have one (E P : Finset Q) : ∃ L : Finset Q, L.card ≤ d ∧
      ∀ ⦃h C⦄, h ≤ H → Seen δ S h C → C ∩ E = P →
        ∃ C', Seen δ S h C' ∧ C' ∩ E = P ∧ C' ∩ F = L := by
    let good : ℕ → Prop := fun j ↦ j ≤ H ∧ ∃ C, Seen δ S j C ∧ C ∩ E = P
    by_cases e : ∃ j, good j
    · obtain ⟨a,C,⟨w,l,rfl⟩,u⟩ := Nat.find_spec e
      refine ⟨_,b ⟨w,l.trans a,rfl⟩,?_⟩
      intro h V y z f
      exact ⟨_,⟨w,l.trans (Nat.find_min' e ⟨y,V,z,f⟩),rfl⟩,u,rfl⟩
    refine ⟨∅,by simp,?_⟩
    intro h V y z f
    exact (e ⟨h,y,V,z,f⟩).elim
  choose L a c using one
  exact ⟨L,a,fun _ _ h j E ↦ c E _ h j rfl⟩

variable {L₀ : Finset Q → Finset Q → Finset Q}

def library (L₀ : Finset Q → Finset Q → Finset Q) (K : ℕ) :=
  insert (∅ : Finset Q) (univ.biUnion fun x : Q ↦ branch L₀ K {x} {x})

theorem library_cost (a : Probes δ S F H d L₀) (K : ℕ) :
    (library L₀ K).card ≤ Fintype.card Q * (2*d+1)^K + 1 := by
  refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
  rw [← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun _ _ ↦ branch_cost a.size _ _ _)

theorem single_mem (x : Q) : ({x} : Finset Q) ∈ library L₀ K := by
  apply mem_insert_of_mem
  apply mem_biUnion.mpr
  refine ⟨x,mem_univ _,?_⟩
  cases K with
  | zero => exact mem_singleton_self _
  | succ k => exact mem_insert_self ..

#print axioms probes

end Cerny153
