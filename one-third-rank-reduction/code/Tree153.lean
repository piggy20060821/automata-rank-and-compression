/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Roots153

/-!
# A two-way decision tree for enumerating the local test sets
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} [DecidableEq Q] {X Y S F C E P R : Finset Q} {x y z : Q}
    {n m k h d H L B J K D T G N U V M j s t r q W i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {𝒢 : ℕ → Finset Q → Prop}
    {Dct I : Finset (Finset Q)} {g : Q → Q}


variable {L₀ : Finset Q → Finset Q → Finset Q}

/-- E records queried labels and P records its positive answers. -/
def branch (L₀ : Finset Q → Finset Q → Finset Q) :
    ℕ → Finset Q → Finset Q → Finset (Finset Q)
  | 0, _, P => {P}
  | n+1, E, P => insert P ((L₀ E P).biUnion fun y ↦
      branch L₀ n (insert y E) P ∪ branch L₀ n (insert y E) (insert y P))

theorem branch_cost (b : ∀ E P, (L₀ E P).card ≤ d)
    (n : ℕ) (E P : Finset Q) :
    (branch L₀ n E P).card ≤ (2*d+1)^n := by
  induction n generalizing E P with
  | zero => simp [branch]
  | succ n ih =>
    rw [branch,pow_succ]
    apply (card_insert_le ..).trans
    have u : 1 ≤ (2*d+1)^n := Nat.one_le_pow n _ (by omega)
    refine Nat.add_le_add (le_trans ?_ (by
      exact le_of_eq (show d * ((2*d+1)^n + (2*d+1)^n) = (2*d+1)^n * (2*d) by ring))) u |>.trans
      (le_of_eq (by ring))
    apply (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (b E P))
    intro y _
    exact (card_union_le ..).trans (Nat.add_le_add (ih _ _) (ih _ _))

theorem branch_mem {A F : Finset Q}
    (b : (F \ E).card ≤ n)
    (base : E ⊆ Y) (close : F ⊆ Y)
    (step : ∀ E' : Finset Q, E ⊆ E' → E' ⊆ Y → ¬ A ⊆ E' →
      ∃ y ∈ L₀ E' (A ∩ E'), y ∈ F ∧ y ∉ E') :
    A ∈ branch L₀ n E (A ∩ E) := by
  induction n generalizing E with
  | zero =>
    have v : A ⊆ E := by
      by_contra h
      obtain ⟨y,_,m,e⟩ := step E Subset.rfl base h
      have u : 0 < (F \ E).card := card_pos.mpr ⟨_,mem_sdiff.mpr ⟨m,e⟩⟩
      omega
    simp [branch,inter_eq_left.mpr v]
  | succ n ih =>
    rw [branch]
    by_cases v : A ⊆ E
    · exact mem_insert.mpr (.inl (inter_eq_left.mpr v).symm)
    obtain ⟨y,m,l,e⟩ := step E Subset.rfl base v
    have lt : (F \ insert y E).card < (F \ E).card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))).mpr ?_
      exact ⟨y,mem_sdiff.mpr ⟨l,e⟩,fun z ↦ (mem_sdiff.mp z).2 (mem_insert_self ..)⟩
    have next := ih (E:=insert y E) (by omega)
      (insert_subset (close l) base) (fun E' t ↦ step _ ((subset_insert _ _).trans t))
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    refine ⟨y,m,mem_union.mpr ?_⟩
    by_cases h : y ∈ A
    · right
      have s : A ∩ insert y E = insert y (A ∩ E) := by
        ext x
        simp only [mem_inter,mem_insert]
        by_cases c : x = y
        · simp [c,h]
        simp [c]
      rwa [s] at next
    left
    have s : A ∩ insert y E = A ∩ E := by
      ext x
      by_cases c : x = y
      · simp [c,h]
      simp [c]
    rwa [s] at next

#print axioms branch_mem

end Cerny153
