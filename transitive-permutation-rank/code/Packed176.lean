/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Entry176
public import After174

/-!
# Counting realized fibres on a protected starting set at the actual short deadline
-/

@[expose] public section

noncomputable section

namespace Cerny176.Traces

open Finset Cerny104 Cerny105 Cerny110 Cerny171 Cerny173 Cerny175.Requests
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S P B Z : Finset Q} {u v w : List A} {q x y : Q}
    {s t c p σ θ ε : ℝ} {a b d h k j m n l r J D L : ℕ}
    {F G : Finset (Finset Q)}

/-- Every sampled b-set can be absorbed. The count uses the actual capacity
of one trace at the same deadline. -/
theorem count_entry (offer : Ready δ P b L) (X : Finset Q)
    (cap : ∀ w : List A, w.length ≤ L → #(X ∩ entered δ P w) ≤ h) :
    (#X).choose b ≤ #(traces (entrySets δ P L) X) * h.choose b := by
  rw [← card_powersetCard]
  apply capacity
  intro B hb
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
  obtain ⟨w,hw,hit⟩ := offer B sz.le
  exact ⟨X ∩ entered δ P w,mem_image.mpr ⟨_,mem_entries.mpr ⟨w,hw,rfl⟩,rfl⟩,
    subset_inter sub hit,sz,cap w hw⟩

theorem count_sauer (offer : Ready δ P b L) (X : Finset Q)
    (cap : ∀ w : List A, w.length ≤ L → #(X ∩ entered δ P w) ≤ h)
    (limit : Limited (entrySets δ P L) d) :
    (#X).choose b ≤ tally #X d * h.choose b :=
  (count_entry offer X cap).trans (Nat.mul_le_mul_right _ (trace_bound limit X))

theorem count_marked (offer : Ready δ P b L) (sub : P ⊆ X)
    (rate : Rate δ X c) (pc : 0 < c) (scale : (L : ℝ) < c*(h+1))
    (limit : Limited (entrySets δ P L) d) :
    (#X - #P).choose b ≤ tally (#X - #P) d * h.choose b := by
  rw [← card_sdiff_of_subset sub]
  refine count_sauer offer _ ?_ limit
  intro w hw
  have left : (X \ P) \ entered δ P w = X \ entered δ P w := by
    ext x
    have mx : x ∈ P → x ∈ entered δ P w := fun h ↦ inside_iff.mpr (run_mem h _ _)
    simp only [mem_sdiff]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,mt mx h.2⟩,h.2⟩⟩
  have split := card_sdiff_add_card_inter (X \ P) (entered δ P w)
  rw [left,card_sdiff_of_subset sub] at split
  have rank := entered_rank δ P X w
  have loss : lost δ X w ≤ h := by
    by_contra! more
    have hi : (h : ℝ)+1 ≤ lost δ X w := by exact_mod_cast more
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hi pc.le).trans
      ((rate w).trans (Nat.cast_le.mpr hw)))) scale
  unfold lost at loss
  have := card_le_card sub
  omega

theorem count_external (offer : Ready δ P b L)
    (rate : Rate δ X c) (pc : 0 < c) (scale : (L : ℝ) < c*(h+1))
    (limit : Limited (entrySets δ P L) d) :
    (#X).choose b ≤ tally #X d * (h+#P).choose b := by
  refine count_sauer offer X ?_ limit
  intro w hw
  have rank := entered_rank δ P X w
  have split := card_sdiff_add_card_inter X (entered δ P w)
  have loss : lost δ X w ≤ h := by
    by_contra! more
    have hi : (h : ℝ)+1 ≤ lost δ X w := by exact_mod_cast more
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hi pc.le).trans
      ((rate w).trans (Nat.cast_le.mpr hw)))) scale
  unfold lost at loss
  omega

theorem expensive_image
    (short : ∀ w, #(out δ w) ≤ #(out δ v) → v.length ≤ w.length)
    (c : ℝ) :
    ∃ w, Rate δ (out δ w) c ∧
      (v.length : ℝ) ≤ c * ((Fintype.card Q : ℝ) - #(out δ w)) +
       pairs (Fintype.card Q) * (((#(out δ w) - #(out δ v) : ℕ) : ℝ)) := by
  obtain ⟨w,opt⟩ := Cerny174.Events.cheapest (out δ) (fun S ↦ c * #S)
    (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨w,fun u ↦ ?_,?_⟩
  · have hi := opt (w ++ u)
    rw [out_append,List.length_append,Nat.cast_add] at hi
    rw [lost,Nat.cast_sub (go_le ..)]
    linarith only [hi]
  · have lo := opt []
    rw [show out δ [] = univ by simp [out],card_univ,List.length_nil,Nat.cast_zero] at lo
    obtain ⟨u,hw,hh⟩ := finish_rank (δ := δ) ⟨v,le_rfl⟩ (out δ w)
    have pay : (v.length : ℝ) ≤ (w.length : ℝ) +
        pairs (Fintype.card Q) * (((#(out δ w)-#(out δ v) : ℕ) : ℝ)) := by
      exact_mod_cast show v.length ≤ w.length + pairs (Fintype.card Q) *
          (#(out δ w)-#(out δ v)) from
        (short (w ++ u) (by rw [out_append];exact hw)).trans
          (by simpa using Nat.add_le_add_left hh w.length)
    linarith only [lo,pay]

theorem time_and_count (hv : Bottom δ v)
    (short : ∀ w, #(out δ w) ≤ #(out δ v) → v.length ≤ w.length)
    (pc : 0 < c) :
    ∃ w P, P ⊆ out δ w ∧ Rigid δ P ∧ #P = #(out δ v) ∧
      Rate δ (out δ w) c ∧
      (v.length : ℝ) ≤ c * ((Fintype.card Q : ℝ) - #(out δ w)) +
       pairs (Fintype.card Q) * (((#(out δ w) - #(out δ v) : ℕ) : ℝ)) ∧
      ∀ b d h : ℕ, (pairs (Fintype.card Q) : ℝ) * b < c*(h+1) →
        Limited (entrySets δ P (pairs (Fintype.card Q)*b)) d →
          (#(out δ w)-#P).choose b ≤ tally (#(out δ w)-#P) d * h.choose b := by
  obtain ⟨w,rate,bill⟩ := expensive_image short c
  obtain ⟨P,sub,sz,rigid⟩ := bottom_core hv w
  refine ⟨w,P,sub,rigid,sz,rate,bill,fun b d h scale lim ↦ ?_⟩
  exact count_marked (ready_pairs ⟨v,sz.ge⟩ rigid b) sub rate pc (by
    simpa only [Nat.cast_mul] using scale) lim

#print axioms time_and_count
#print axioms count_marked
#print axioms count_external
#print axioms expensive_image

end Cerny176.Traces
