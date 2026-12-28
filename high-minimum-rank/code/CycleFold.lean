/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import Savings

/-!
# A circular binary family with rank one third of the number of states

The letter false is a cyclic rotation. The letter true sends 0 to r.
We count time in rotations and keep the two letters separate.
-/
@[expose] public section
noncomputable section
namespace Cerny175.Example

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

abbrev State (r : ℕ) := Fin (3*r)
variable {r : ℕ} (hr : 0 < r)

def step : Bool → State r → State r
  | false, x => if h : x.val+1 < 3*r then ⟨x.val+1,h⟩ else ⟨0,by have positive := hr; omega⟩
  | true, x => if x.val = 0 then ⟨r,by have positive := hr; omega⟩ else x

theorem rotate_val (x : State r) :
    (step hr false x).val = if x.val+1 < 3*r then x.val+1 else 0 := by
  simp only [step]
  split <;> rfl

theorem fold_val (x : State r) :
    (step hr true x).val = if x.val = 0 then r else x.val := by
  simp only [step]
  split <;> rfl

theorem rotate_injective : Function.Injective (step hr false) := by
  intro x y eq
  have h := congrArg Fin.val eq
  rw [rotate_val, rotate_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

def rot (j : ℕ) := List.replicate j false

theorem rot_step (j : ℕ) : rot (j+1) = rot j ++ [false] := by
  simp [rot, List.replicate_add]

theorem rot_value (x : State r) {j : ℕ} (hj : j ≤ 3*r) :
    (run (step hr) (rot j) x).val =
      if x.val+j < 3*r then x.val+j else x.val+j-3*r := by
  induction j with
  | zero => simp [rot, run, x.isLt]
  | succ j ih =>
    rw [rot_step, run_cat, Function.comp_apply]
    change (step hr false _).val = _
    rw [rotate_val, ih (by omega)]
    split_ifs <;> omega

theorem connected : TransitiveAction (step hr) := by
  intro x y
  let j := if x.val ≤ y.val then y.val-x.val else 3*r-x.val+y.val
  have small : j ≤ 3*r := by unfold j; split <;> omega
  refine ⟨rot j, Fin.ext ?_⟩
  rw [rot_value hr x small]
  unfold j
  split_ifs <;> omega

/-- One fold immediately before each rotation. -/
def block : ℕ → List Bool
  | 0 => []
  | j+1 => block j ++ [true, false]

theorem block_length (j : ℕ) : (block j).length = 2*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [block, ih]; omega

theorem block_value (x : State r) {j : ℕ} (hj : j ≤ r) :
    (run (step hr) (block j) x).val =
      if x.val=0 ∧ 0<j then r+j else if x.val+j < 3*r then x.val+j
      else if x.val+j=3*r then 0 else x.val+j-2*r := by
  induction j with
  | zero => simp [block, run, x.isLt]
  | succ j ih =>
    rw [block,run_cat,Function.comp_apply]
    change (step hr false (step hr true _)).val = _
    rw [rotate_val,fold_val,ih (by omega)]
    split_ifs <;> omega

def pre (r : ℕ) := block r ++ rot (2*r)
def finish (r : ℕ) := block r ++ rot r ++ block (r-1) ++ [true]

include hr in
theorem finish_rot : finish r ++ [false] = block r ++ rot r ++ block r := by
  have e : block (r-1) ++ [true,false] = block r := by
    exact congrArg block (Nat.sub_add_cancel hr)
  simp only [finish,List.append_assoc,List.cons_append,List.nil_append,e]

include hr in
theorem finish_length : (finish r).length = 5*r-1 := by
  simp only [finish,List.length_append,block_length,rot,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

theorem pre_value (x : State r) :
    1 ≤ (run (step hr) (pre r) x).val ∧ (run (step hr) (pre r) x).val ≤ 2*r ∧
    (1 ≤ x.val → x.val ≤ 2*r → run (step hr) (pre r) x = x) := by
  rw [pre, run_cat, Function.comp_apply]
  simp only [← Fin.val_inj]
  rw [rot_value hr _ (by omega),block_value hr _ le_rfl]
  split_ifs <;> omega

theorem finish_bound (x : State r) :
    r+1 ≤ (run (step hr) (finish r ++ [false]) x).val ∧
      (run (step hr) (finish r ++ [false]) x).val ≤ 2*r := by
  rw [finish_rot hr,run_cat,run_cat,Function.comp_apply,Function.comp_apply]
  rw [block_value hr _ le_rfl,rot_value hr _ (by omega),block_value hr _ le_rfl]
  split_ifs <;> omega

/-- Count the elements in a band of positive integer representatives. -/
theorem band_upper {S : Finset (State r)} {j t : ℕ}
    (h : ∀ x ∈ S, j+1 ≤ x.val ∧ x.val ≤ j+t) : S.card ≤ t := by
  rw [← card_range t]
  apply card_le_card_of_injOn (fun x : State r => x.val-(j+1))
  · intro x hx
    obtain ⟨a,b⟩ := h x hx
    change x.val - (j+1) ∈ range t
    rw [mem_range]
    omega
  · intro x hx y hy eq
    obtain ⟨a,b⟩ := h x hx
    obtain ⟨c,d⟩ := h y hy
    apply Fin.ext
    dsimp at eq
    omega

theorem band_lower {t : ℕ} (fit : t < 3*r) (w : List Bool)
    (h : ∀ x y : State r, 1 ≤ x.val → x.val ≤ t → 1 ≤ y.val → y.val ≤ t →
      run (step hr) w x = run (step hr) w y → x = y) :
    t ≤ (out (step hr) w).card := by
  let g : Fin t → State r := fun x => ⟨x.val+1,by omega⟩
  have bound (x : Fin t) : 1 ≤ (g x).val ∧ (g x).val ≤ t := by
    dsimp [g]
    omega
  have num : (univ : Finset (Fin t)).card = t := by simp
  refine num.ge.trans (card_le_card_of_injOn (fun x => run (step hr) w (g x)) ?_ ?_)
  · intro x _
    exact run_mem (mem_univ _) _ _
  · intro x _ y _ eq
    have e := congrArg Fin.val (h (g x) (g y) (bound x).1 (bound x).2 (bound y).1 (bound y).2 eq)
    exact Fin.ext (Nat.succ.inj e)

theorem pre_size : (out (step hr) (pre r)).card = 2*r := by
  apply le_antisymm
  · apply band_upper (j:=0)
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_go.mp hy
    simpa only [Nat.zero_add] using And.intro (pre_value hr x).1 (pre_value hr x).2.1
  · apply band_lower hr (by omega)
    intro x y a b c d e
    rwa [(pre_value hr x).2.2 a b,(pre_value hr y).2.2 c d] at e

theorem finish_upper : (out (step hr) (finish r)).card ≤ r := by
  have m : (out (step hr) (finish r ++ [false])).card ≤ r := by
    apply band_upper (j:=r)
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_go.mp hy
    have := finish_bound hr x
    omega
  rwa [out_append,go_one,card_image_of_injective _ (rotate_injective hr)] at m

end Cerny175.Example
