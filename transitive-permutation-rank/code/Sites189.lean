/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Domain189

/-!
# The cost of the additional columns and prescribed outputs
-/

@[expose] public section

noncomputable section

namespace Cerny189.Small

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny189.Follow Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j q a c : ℕ} {p : List A}
    {I : Type*} [DecidableEq I] {J : Finset I} {g : I → Q → ℝ} {f : Q → ℝ}


variable {T : Finset (List A × Q)}

def targets (T : Finset (List A × Q)) (v : List A) :=
  (T.filter fun j ↦ j.1 = v).image Prod.snd

omit [Fintype Q] in
theorem targets_sum (T : Finset (List A × Q)) :
    ∑ v ∈ T.image Prod.fst, (targets T v).card ≤ T.card := by
  have c := card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=T) (t:=T.image Prod.fst)
    (fun _ hx ↦ mem_image_of_mem _ hx)
  exact (sum_le_sum fun _ _ ↦ card_image_le).trans c.ge

theorem visits (lib : Library δ z B h k e L) (mv : menu B h U)
    (d : Delta δ z L U e T) (sz : Cap δ R z ((k+1)*B) q c) :
    (visit δ z T R []).card ≤ q*e + h*(h+1)^k*c := by
  let W := T.image Prod.fst
  let rows (v : List A) := sources δ R (v++z) (targets T v)
  have sub : visit δ z T R [] ⊆ W.biUnion rows := by
    intro x hx
    obtain ⟨xr,j,hj,eq⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨j.1,mem_image_of_mem _ hj,mem_sources.mpr
      ⟨xr,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,eq.symm⟩⟩⟩
  have incl : W ⊆ shift U L := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (mem_product.mp (d.sub hj)).1
  have card : W.card ≤ h*(h+1)^k := (card_le_card incl).trans
    ((shift_card U L).trans (Nat.mul_le_mul mv.1 lib.size))
  have each (w : List A) (hw : w ∈ W) : (rows w).card ≤ q*(targets T w).card+c := by
    refine sz _ ?_ _
    obtain ⟨u,hu,v,hv,rfl⟩ := shift_mem.mp (incl hw)
    rw [List.length_append,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (lib.cost _ hv) (mv.2 _ hu)
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum each).trans ?_))
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((targets_sum T).trans d.size))
    (Nat.mul_le_mul_right _ card)

omit [Fintype Q] [DecidableEq A] in
theorem Cap.sites (sz : Cap δ R z B q c) (cost : u.length ≤ B) (P : Finset Q) :
    (sources δ R u P).card ≤ q*P.card+c := by
  have sub : sources δ R u P ⊆ sources δ R (u++z) (go δ P z) := by
    intro x hx
    obtain ⟨m,p⟩ := mem_sources.mp hx
    exact mem_sources.mpr ⟨m,mem_go.mpr ⟨_,p,by rw [run_cat]; rfl⟩⟩
  exact (card_le_card sub).trans ((sz _ cost _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (go_le ..)) _))

end Cerny189.Small
