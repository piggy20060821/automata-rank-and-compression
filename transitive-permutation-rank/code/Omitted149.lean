/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Erasure149

/-!
# The two sides of the first erased distinction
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

theorem far (sc : TransitiveAction δ) (r : Rigid δ S T L) (col : collapse δ v S z)
    (req : Required δ S J) (d₁ : u.length + v.length ≤ K)
    (d₂ : w.length + Fintype.card Q + v.length ≤ J)
    (c : Fintype.card Q + v.length + K ≤ L)
    (m : x ∈ inv δ S u \ inv δ S w) :
    ∃ y ∈ inv δ S w \ inv δ S u, ¬ MeetBy δ K x y := by
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  obtain ⟨p,g,e⟩ := sc.short z x
  obtain ⟨q,t⟩ := req ((v++p)++w) (by simp only [List.length_append]; omega)
  rw [run_cat,Function.comp_apply] at t
  let y := run δ (v++p) q
  have h : y ∈ inv δ S w := mem_inv.mpr t
  have f : ¬MeetBy δ K x y := by
    intro b
    have l := r.iso col (w:=p) (y:=y) (run_mem (mem_univ q) ..) (e ▸ b) (by omega)
    exact n ((l.trans e) ▸ h)
  refine ⟨y,mem_sdiff.mpr ⟨h,fun j ↦ f ?_⟩,f⟩
  exact ⟨u++v,by rwa [List.length_append],(col.inv _ _ a).trans (col.inv _ _ j).symm⟩

structure Twin (δ : A → Q → Q) (D K : ℕ) (a : A) (P R : Finset Q) : Prop where
  left : P.Nonempty
  right : R.Nonempty
  split : Disjoint P R
  omitL : Disjoint (out δ [a]) P
  omitR : Disjoint (out δ [a]) R
  cheapL : ∃ u : List A, u.length ≤ K ∧ ∃ y, collapse δ u P y
  cheapR : ∃ u : List A, u.length ≤ K ∧ ∃ y, collapse δ u R y
  farL : ∀ x ∈ P, ∃ y ∈ R, ¬ MeetBy δ K x y
  farR : ∀ y ∈ R, ∃ x ∈ P, ¬ MeetBy δ K y x
  tests : ∀ u : List A, u.length ≤ D → (Hit δ u P ↔ Hit δ u R)

theorem sides (sc : TransitiveAction δ) (r : Rigid δ S T L) (col : collapse δ v S z)
    (req : Required δ S J) (du : u.length + D ≤ T) (dw : w.length + D ≤ T)
    (t₁ : T + v.length ≤ K) (t₂ : T + Fintype.card Q + v.length ≤ J)
    (t₃ : Fintype.card Q + v.length + K ≤ L)
    (neq : inv δ S u ≠ inv δ S w) (e : inv δ S ([a]++u) = inv δ S ([a]++w)) :
    Twin δ D K a (inv δ S u \ inv δ S w) (inv δ S w \ inv δ S u) := by
  have c : T + v.length ≤ L := by omega
  constructor
  · exact sdiff_nonempty.mpr fun h ↦ neq (r.equal col (by omega) (by omega) h)
  · exact sdiff_nonempty.mpr fun h ↦ neq.symm (r.equal col (by omega) (by omega) h)
  · exact disjoint_left.mpr fun _ h j ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp j).1
  · exact missed e
  · exact missed e.symm
  · exact ⟨u++v,by rw [List.length_append]; omega,z,fun x m ↦ col.inv _ _ (mem_sdiff.mp m).1⟩
  · exact ⟨w++v,by rw [List.length_append]; omega,z,fun x m ↦ col.inv _ _ (mem_sdiff.mp m).1⟩
  · exact fun _ h ↦ far sc r col req (by omega) (by omega) t₃ h
  · exact fun _ h ↦ far sc r col req (by omega) (by omega) t₃ h
  intro p g
  exact ⟨r.both col (by omega) (by omega) c,r.both col (by omega) (by omega) c⟩

theorem omitted (sc : TransitiveAction δ) (r : Rigid δ S T L)
    (col : collapse δ v S z) (req : Required δ S J)
    (hard : Hard δ X H) (drop : ∃ w, (go δ X w).card < X.card)
    (cost : Fintype.card Q - 1 + v.length ≤ H)
    (deep : 2*(Fintype.card Q+v.length)+D ≤ T)
    (t₁ : T + v.length ≤ K) (t₂ : T + Fintype.card Q + v.length ≤ J)
    (t₃ : Fintype.card Q + v.length + K ≤ L) :
    ∃ a P R, Twin δ D K a P R := by
  obtain ⟨x,h⟩ := req [] (Nat.zero_le _)
  obtain ⟨a,p,q,u,f,j,e⟩ := erased sc ⟨_,h⟩ col hard cost drop r (by omega) (by omega)
  exact ⟨a,_,_,sides sc r col req (by omega) (by omega) t₁ t₂ t₃ j e⟩

#print axioms omitted

end Cerny149
