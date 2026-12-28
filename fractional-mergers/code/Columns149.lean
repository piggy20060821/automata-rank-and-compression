/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Maximum149

/-!
# A short merging target gives an antichain of inverse images
-/

@[expose] public section

noncomputable section

namespace Cerny149

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A}
    {n m k j t H L B J K D T G N : ℕ} {d b ε : ℝ} {f g h r : Q → ℝ} 
    {a : A} {w₀ : List A}

def inv (δ : A → Q → Q) (S : Finset Q) (u : List A) := sources δ univ u S

theorem mem_inv : x ∈ inv δ S u ↔ run δ u x ∈ S := by
  simp [inv,mem_sources]

@[simp] theorem inv_nil (δ : A → Q → Q) (S : Finset Q) : inv δ S [] = S := by
  ext x
  simp [mem_inv]

theorem inv_cat (δ : A → Q → Q) (S : Finset Q) (u v : List A) :
    inv δ S (u++v) = inv δ (inv δ S v) u := by
  ext x
  simp only [mem_inv,run_cat,Function.comp_apply]

theorem Required.inv (r : Required δ S J) (cost : t + u.length ≤ J) :
    Required δ (Cerny149.inv δ S u) t := by
  intro w c
  obtain ⟨x,p⟩ := r (w++u) (by rw [List.length_append]; omega)
  exact ⟨x,mem_inv.mpr (by simpa only [run_cat,Function.comp_apply] using p)⟩

theorem collapse.inv (c : collapse δ v S z) (u : List A) :
    collapse δ (u++v) (Cerny149.inv δ S u) z := by
  intro x m
  rw [run_cat,Function.comp_apply]
  exact c _ (mem_inv.mp m)

/-- Every inverse column of depth at most T is maximal among subsets
merged in L steps. -/
def Rigid (δ : A → Q → Q) (S : Finset Q) (T L : ℕ) : Prop :=
  ∀ ⦃u : List A⦄, u.length ≤ T → ∀ ⦃w : List A⦄, w.length ≤ L →
    ∀ ⦃x⦄, collapse δ w (inv δ S u) (run δ w x) → x ∈ inv δ S u

theorem rigid (sc : TransitiveAction δ)
    (mix : Spread δ (ones univ - b • ones X) B ε) (hb : 0 ≤ b)
    (hard : Hard δ X H) (req : Required δ S J)
    (enough : b + ε < (k:ℝ))
    (price : B + (k-1)*(L + (Fintype.card Q - 1)) + T ≤ J)
    (wait : B + k*(L + (Fintype.card Q - 1)) ≤ H) :
    Rigid δ S T L := by
  intro u c w g x col
  have t : B + (k-1)*(w.length + (Fintype.card Q-1)) + u.length ≤ J :=
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right g _)) _) c).trans price
  have a : B + k*(w.length + (Fintype.card Q-1)) ≤ H :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right g _)) _).trans wait
  exact maximal sc mix hb hard (req.inv t) enough le_rfl a col

theorem Rigid.equal (r : Rigid δ S T L) (col : collapse δ v S z)
    (ca : u.length ≤ T) (cb : w.length + v.length ≤ L)
    (sub : inv δ S u ⊆ inv δ S w) : inv δ S u = inv δ S w := by
  apply Subset.antisymm sub
  intro x m
  apply r ca (show (w++v).length ≤ L by rwa [List.length_append])
  rw [col.inv w x m]
  exact fun y h ↦ col.inv _ y (sub h)

theorem Rigid.iso (r : Rigid δ S T L) (col : collapse δ v S z)
    (other : y ∈ out δ (v++w)) (near : MeetBy δ t (run δ w z) y)
    (cost : v.length + w.length + t ≤ L) : y = run δ w z := by
  obtain ⟨p,_,rfl⟩ := mem_go.mp other
  obtain ⟨u,c,e⟩ := near
  have a : p ∈ inv δ S [] := by
    apply r (u:=[]) (Nat.zero_le _) (w:=v++w++u) (by simp only [List.length_append]; omega)
    rw [inv_nil]
    intro q m
    rw [run_cat,Function.comp_apply,Function.comp_apply,← e,run_cat,Function.comp_apply,col _ m]
  rw [inv_nil] at a
  rw [run_cat,Function.comp_apply,col _ a]

#print axioms rigid
#print axioms Rigid.iso

end Cerny149
