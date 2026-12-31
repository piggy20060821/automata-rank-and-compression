/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PeakIteration178
public import FirstLoss178

/-!
# The last discrepancy can be tested by mergers on a single layer
-/

@[expose] public section

noncomputable section

namespace Cerny178.Peak

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ}

open Function

def layer (δ : A → Q → Q) (b : A) (h : ℕ) :=
  out δ (List.replicate h b) \ out δ (List.replicate (h+1) b)

/-- Membership in the difference is tested at h, while the last actual
discrepancy may occur much later. -/
theorem affected {j : ℕ} (le : h ≤ j)
    (c : Gap δ b (List.replicate j b ++ t) v y)
    (m : i ∈ changed δ b (List.replicate j b ++ t) v y) :
    run δ (List.replicate h b) i ∈ layer δ b h := by
  rw [reps]
  refine mem_sdiff.mpr ⟨(layer_mem δ b h _).mpr ⟨i,rfl⟩,fun out' ↦ ?_⟩
  obtain ⟨z,hz⟩ := (layer_mem δ b (h+1) _).mp out'
  rw [iterate_succ_apply] at hz
  have e : (δ b)^[j] (δ b z) = (δ b)^[j] i := by
    rw [← Nat.sub_add_cancel le,iterate_add_apply,iterate_add_apply,hz]
  have p := c.same z
  simp only [List.append_assoc,run_cat,comp_apply,reps,ret_comm,e] at p
  apply (mem_filter.mp m).2
  simpa only [List.append_assoc,run_cat,comp_apply,reps,ret_comm] using p

theorem layer_gap (b : A) (h : ℕ) (z : Q)
    (hz : z ∈ out δ (List.replicate h b)) (t : List A)
    (diff : ¬ (run δ (t++v) z = y ↔ run δ (t++v) (ret (δ b) z) = y)) :
    ∃ w : List A, w.length ≤ 2*Fintype.card Q ∧ Gap δ b w v y ∧ h ≤ Fintype.card Q ∧
      ∀ i ∈ changed δ b w v y, run δ (List.replicate h b) i ∈ layer δ b h := by
  have visible : ∃ i, run δ v i = y := by
    by_contra! no
    exact diff (by rw [run_cat]; exact iff_of_false (no _) (no _))
  obtain ⟨a,la,ne⟩ := short_test δ (p := z) (q := ret (δ b) z) v y visible ⟨t,diff⟩
  obtain ⟨i,rfl⟩ := (layer_mem δ b h z).mp hz
  obtain ⟨j,le,lj,xj,same⟩ :=
    tail_last (δ b) (fun x ↦ run δ (a++v) x = y) h ⟨i,ne⟩
  have gap : Gap δ b (List.replicate j b ++ a) v y := by
    constructor
    · simpa only [List.append_assoc,run_cat,comp_apply,reps] using xj
    · simpa only [List.append_assoc,run_cat,comp_apply,reps] using same
  exact ⟨_,by rw [List.length_append,List.length_replicate]; omega,gap,le.trans lj,
    fun _ m ↦ affected le gap m⟩

/-- A menu on each base point of the layer, with no bound on layer size. -/
def CanPool (δ : A → Q → Q) (K : ℕ) (b : A) (h : ℕ) :=
  ∀ i ∈ layer δ b h, Joins δ K (K*Fintype.card Q) (layer δ b h) i

theorem live_column (c : CanPool δ K b h)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (pb : 0 ≤ β)
    (mf : β * Fintype.card Q ≤ mass f)
    (s : Silent δ v y f x (rate H (Fintype.card Q)) e) (pos : 0 < Fintype.card Q)
    (pk : 1 ≤ K) (ph : 4 ≤ H) (budget : 4*K*(K+1) ≤ H)
    (tiny : 512*H*Fintype.card Q*e^2 < β^2) :
    Cerny178.Stable δ b v y h := by
  intro z hz a
  by_contra diff
  obtain ⟨w,lw,gap,hn,inside⟩ := layer_gap b h z hz a diff
  obtain ⟨i,hi⟩ := changed_ne gap
  have menu : Joins δ K ((K+1)*Fintype.card Q) (changed δ b w v y) i := by
    have q := (c _ (inside i hi)).pull (t := List.replicate h b) (i := i) inside
    apply q.extend
    rw [List.length_replicate,Nat.add_mul,one_mul]
    omega
  have pβ : 0 < β := by
    by_contra! le
    have e0 := le_antisymm le pb
    rw [e0] at tiny
    exact (show 0^2 ≤ (512:ℝ)*H*Fintype.card Q*e^2 by simp; positivity).not_gt tiny
  obtain ⟨hr,hu⟩ := good_discount pos (by omega : 1 ≤ H)
  exact no_growth (r := rate H (Fintype.card Q)) δ nn hr hu pβ
    (show (0:ℝ) < β/(8*K) by positivity) mf i
    (increase sc nn gap lw s rfl pos pk budget ph pβ tiny hi menu)

#print axioms live_column

end Cerny178.Peak
