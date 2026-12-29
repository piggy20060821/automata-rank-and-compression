/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Stars111

/-!
# Testing an expensive rank threshold by whole neighborhoods
-/

@[expose] public section

noncomputable section

namespace Cerny111

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}


open Cerny110

variable {P S T : Finset Q} {p : Q} {β : A → Q → Q}

variable [Fintype Q]

/-- A left rank plateau does not constrain the chosen word to be shortest. -/
def Stuck (δ : A → Q → Q) (w : List A) (t : ℕ) : Prop :=
  ∀ v : List A, v.length ≤ t → (out δ w).card ≤ (out δ (v ++ w)).card

def cell (δ : A → Q → Q) (w : List A) (x : Q) :=
  univ.filter (fun y ↦ run δ w y = run δ w x)

theorem mem_cell : y ∈ cell δ w x ↔ run δ w y = run δ w x := by
  simp [cell]

theorem self_cell (δ : A → Q → Q) (w : List A) (x : Q) :
    x ∈ cell δ w x := mem_cell.mpr rfl

theorem left_sub (δ : A → Q → Q) (v w : List A) :
    out δ (v ++ w) ⊆ out δ w := by rw [out_append]; exact go_sub ..

theorem Stuck.hit (st : Stuck δ w t) (x : Q) : Hit δ (cell δ w x) t := by
  intro v d
  have eq := eq_of_subset_of_card_le (left_sub δ v w) (st v d)
  have hx : run δ w x ∈ out δ (v ++ w) := eq.symm ▸ run_mem (mem_univ x) _ _
  obtain ⟨p,_,e⟩ := mem_go.mp hx
  rw [run_cat,Function.comp_apply] at e
  exact ⟨p,mem_cell.mpr e⟩

theorem Stuck.right (st : Stuck δ w (t + v.length)) :
    Stuck δ (v ++ w) t := by
  intro u d
  rw [← List.append_assoc]
  exact (card_le_card (left_sub δ v w)).trans (st _ (by rw [List.length_append];omega))

/-- If S is hit by every short prefix then a cheap center for S must itself lie in S. -/
theorem centers (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (hit : Hit δ S (Fintype.card Q - 1)) (sub : S ⊆ near δ univ h x) : x ∈ S := by
  obtain ⟨v,d,e,k⟩ := star_word sc safe x
  obtain ⟨q,b⟩ := hit v d
  obtain rfl := (k q).mp (sub b)
  rwa [e] at b

/-- An explicit way to reduce the rank from the left. -/
theorem shortcut (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (sub : cell δ w y ⊆ near δ univ h x)
    (diff : run δ w x ≠ run δ w y) :
    ∃ v : List A, v.length ≤ Fintype.card Q - 1 ∧
      (out δ (v ++ w)).card < (out δ w).card := by
  by_contra! b
  have st : Stuck δ w (Fintype.card Q - 1) := b
  exact diff (mem_cell.mp (centers sc safe (st.hit _) sub))

/-- Every block of short pair diameter is a maximal clique. -/
theorem Stuck.maximal (st : Stuck δ w (Fintype.card Q - 1))
    (sc : TransitiveAction δ) (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (small : ∀ ⦃x⦄, x ∈ cell δ w y → cell δ w y ⊆ near δ univ h x) :
    x ∈ cell δ w y ↔ cell δ w y ⊆ near δ univ h x :=
  ⟨fun b ↦ small b, centers sc safe (st.hit _)⟩

theorem Stuck.rigid (st : Stuck δ w (Fintype.card Q - 1))
    (sc : TransitiveAction δ) (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (cost : u.length ≤ h) (sub : cell δ w y ⊆ cell δ u x) :
    cell δ w y = cell δ u x := by
  apply Subset.antisymm sub
  intro z mz
  apply centers sc safe (st.hit _)
  intro i mi
  exact mem_near.mpr ⟨mem_univ _,⟨u,cost,
      (mem_cell.mp mz).trans (mem_cell.mp (sub mi)).symm⟩⟩

/-- If the right word is cheap as well, no short continuation can properly
coarsen a block, even just locally. -/
theorem Stuck.frozen (st : Stuck δ w (Fintype.card Q - 1))
    (sc : TransitiveAction δ) (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (cost : w.length + u.length ≤ h) (x : Q) :
    cell δ w x = cell δ (w ++ u) x := by
  apply st.rigid sc safe (by rw [List.length_append];omega)
  intro y my
  rw [mem_cell,run_cat,Function.comp_apply,Function.comp_apply,mem_cell.mp my]

theorem Stuck.isolate (st : Stuck δ w (Fintype.card Q - 1))
    (sc : TransitiveAction δ) (safe : Safe δ {p} (Fintype.card Q - 1 + h))
    (sing : cell δ w y = {y}) :
    Safe δ {y} h := by
  have m : y ∈ core δ (Fintype.card Q - 1) := by
    apply mem_core.mpr
    intro v d
    obtain ⟨x,mx⟩ := st.hit y v d
    rw [sing,mem_singleton] at mx
    exact mem_go.mpr ⟨x,mem_univ _,mx⟩
  intro v d z mz
  obtain rfl := mem_singleton.mp mz
  exact transfer sc safe v d m

end Cerny111

