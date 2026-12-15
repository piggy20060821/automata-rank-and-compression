/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Plateau111
public import Path110
public import Deadline105

/-!
# One physical prefix removes all the cheap neighbors of a selected output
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

theorem narrow (safe : Safe δ {p} (v.length + h)) :
    out δ v ∩ near δ univ h (run δ v p) = {run δ v p} := by
  ext y
  rw [mem_inter,mem_singleton]
  constructor
  · rintro ⟨my,m⟩
    obtain ⟨q,_,rfl⟩ := mem_go.mp my
    obtain ⟨u,d,e⟩ := (mem_near.mp m).2
    exact congrArg (run δ v) (safe (v ++ u) (by rw [List.length_append];omega)
      (mem_singleton_self _) (by rw [run_cat];exact e)).symm
  · rintro rfl
    exact ⟨run_mem (mem_univ _) ..,self_near (mem_univ _) ..⟩

theorem profit (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + w.length + h)) (mx : x ∈ out δ w) :
    ∃ v : List A, v.length ≤ Fintype.card Q - 1 ∧ run δ (v ++ w) p = x ∧
      out δ (v ++ w) ∩ near δ (out δ w) h x = {x} ∧
      (out δ (v ++ w)).card + (near δ (out δ w) h x).card ≤ (out δ w).card + 1 := by
  obtain ⟨y,_,e⟩ := mem_go.mp mx
  obtain ⟨v,d,f⟩ := sc.short p y
  have g : run δ (v ++ w) p = x := by rw [run_cat,Function.comp_apply,f,e]
  have b := narrow (v:=v ++ w) (h:=h) (safe.lower (by rw [List.length_append];omega))
  rw [g] at b
  have eq : out δ (v ++ w) ∩ near δ (out δ w) h x = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr
      ⟨g ▸ run_mem (mem_univ _) _ _,self_near mx _ _⟩))
    rw [← b]
    intro z mz
    obtain ⟨m,n⟩ := mem_inter.mp mz
    exact mem_inter.mpr ⟨m,mem_near.mpr ⟨mem_univ _,(mem_near.mp n).2⟩⟩
  have c := card_le_card (union_subset (left_sub δ v w) (near_sub δ (out δ w) h x))
  have d' := card_inter_add_card_union (out δ (v ++ w)) (near δ (out δ w) h x)
  rw [eq,card_singleton] at d'
  exact ⟨v,d,g,eq,by omega⟩

theorem Stuck.kill (st : Stuck δ w (Fintype.card Q - 1))
    (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + w.length + h)) :
    Hard δ (out δ w) h := by
  intro x mx y my c
  obtain ⟨v,d,_,_,k⟩ := profit sc safe mx
  have s := st v d
  have j : (near δ (out δ w) h x).card ≤ 1 := by omega
  exact card_le_one.mp j x (self_near mx ..) y (mem_near.mpr ⟨my,c⟩)

/-- Apply the classical Pin bridge as a virtual witness. Only the
new left prefix and the old word have to be executed. -/
theorem charge (sc : TransitiveAction δ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + 2*w.length +
      (Fintype.card Q - (out δ w).card) + 1))
    (drop : (out δ u).card < (out δ w).card) :
    ∃ v : List A, v.length ≤ Fintype.card Q - 1 ∧
      (out δ (v ++ w)).card < (out δ w).card := by
  obtain ⟨z,d,e⟩ := Cerny105.bridge δ w drop
  by_contra! b
  have st : Stuck δ w (Fintype.card Q - 1) := b
  have c : Hard δ (out δ w) (z ++ w).length := st.kill sc
    (safe.lower (by rw [List.length_append];omega))
  rw [List.append_assoc,out_append,hard_iff.mp c _ le_rfl] at e
  exact lt_irrefl _ e

/-- The lengths of the words are the original lengths, not block prices. -/
theorem reach (sc : TransitiveAction δ) (k : ℕ)
    (safe : Safe δ {p} (Fintype.card Q - 1 + 2*((k-1)*(Fintype.card Q - 1)) + k))
    (possible : (out δ u).card + k ≤ Fintype.card Q) :
    ∃ w : List A, w.length ≤ k*(Fintype.card Q - 1) ∧
      (out δ w).card + k ≤ Fintype.card Q := by
  induction k with
  | zero => exact ⟨[],by simp,by simp [out]⟩
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at safe
    have lp := Nat.mul_le_mul_right (Fintype.card Q - 1) (show k-1 ≤ k by omega)
    obtain ⟨w,d,r⟩ := ih (safe.lower (by omega)) (by omega)
    rw [Nat.succ_mul]
    by_cases b : (out δ w).card + (k+1) ≤ Fintype.card Q
    · exact ⟨w,by omega,b⟩
    obtain ⟨v,c,f⟩ := charge (w:=w) (u:=u) sc (safe.lower (by omega)) (by omega)
    exact ⟨v ++ w,by rw [List.length_append];omega,by omega⟩

end Cerny111
