/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import CoverValues

/-!
# Fractional coverage is a finite linear program with an attained minimum
-/

@[expose] public section

noncomputable section

namespace Cerny195
namespace Limit

open Finset Cerny104 Cerny105
open scoped Classical

open Filter Topology Real Binary Play

variable {Q A I : Type} [Fintype Q] [DecidableEq Q] [Fintype I]
    {δ : A → Q → Q} {p : I → ℝ} {w : I → List A} {k : ℕ}

def box (δ : A → Q → Q) (k : ℕ) : Set ((Q → Q) → ℝ) :=
  {p | Joint δ k p (shortName δ) ∧ ∀ f, p f ≤ 1}

theorem box_compact (δ : A → Q → Q) (k : ℕ) : IsCompact (box δ k) := by
  let constraint (S : Finset Q) : Set ((Q → Q) → ℝ) :=
    {p | 1 ≤ ∑ f, p f * (if (go δ S (shortName δ f)).card = 1 then 1 else 0)}
  have closed (S : Finset Q) : IsClosed (constraint S) := by
    apply isClosed_le continuous_const
    exact continuous_finsetSum _ fun f _ ↦ (continuous_apply f).mul continuous_const
  have eq : box δ k = Set.Icc (0 : (Q → Q) → ℝ) 1 ∩
      ⋂ S : Finset Q, ⋂ (_ : 2 ≤ S.card), ⋂ (_ : S.card ≤ k), constraint S := by
    ext a
    simp only [box,Set.mem_ofPred_eq,Joint,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    exact ⟨fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right
    (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ closed S)

theorem reduce_cost {c : ℝ} (h : c ∈ prices δ k) :
    ∃ a ∈ box δ k, bill a (shortName δ) ≤ c := by
  obtain ⟨J,f,p,w,g,rfl⟩ := h
  obtain ⟨first,e⟩ := collect_cover g
  obtain ⟨last,l⟩ := cap_cover first
  exact ⟨_,⟨last,fun _ ↦ min_le_left _ _⟩,l.trans e⟩

theorem attained (s : Sync δ) (k : ℕ) :
    ∃ a ∈ box δ k, cost δ k = bill a (shortName δ) := by
  obtain ⟨b,hb,_⟩ := reduce_cost (s.feasible k)
  have cont : Continuous (fun a : (Q → Q) → ℝ ↦ bill a (shortName δ)) :=
    continuous_finsetSum _ (fun f _ ↦ (continuous_apply f).mul continuous_const)
  obtain ⟨a,ha,low⟩ := (box_compact δ k).exists_isMinOn ⟨b,hb⟩ cont.continuousOn
  refine ⟨a,ha,IsLeast.csInf_eq (s:=prices δ k) ⟨feasible ha.1,?_⟩⟩
  intro c hc
  obtain ⟨z,hz,le⟩ := reduce_cost hc
  exact (low hz).trans le

theorem limit_upper {n : ℕ} {r : ℝ} (up : Upper n k r)
    (num : Fintype.card Q = n) (s : Sync δ) :
    (shortest δ:ℝ) ≤ r * cost δ k := by
  obtain ⟨a,ha,eq⟩ := attained s k
  obtain ⟨v,hv,l⟩ := up Q A (Q → Q) δ _ _ num ha.1
  rw [eq]
  exact (Nat.cast_le.mpr (shortest_le hv)).trans l

theorem exact_endpoint (s : Sync δ) (hn : 2 ≤ Fintype.card Q) :
    cost δ (Fintype.card Q) = (shortest δ:ℝ) := by
  refine (cost_le (s.feasible _)).antisymm ?_
  simpa only [one_mul] using limit_upper (all_upper hn) rfl s

#print axioms attained
#print axioms exact_endpoint

end Limit
end Cerny195
