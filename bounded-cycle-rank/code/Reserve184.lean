/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Bill184
public import Tests149

/-!
# Exact support charge for a random block
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

namespace Shade
universe uQ uA uI
variable {Q : Type uQ} {A : Type uA} {I : Type uI}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B : ℝ}

theorem spot (sc : TransitiveAction δ) (hf : 0 ≤ f) (rich : ∃ x, 1 ≤ f x)
    (amount : Q → ℝ) (h : 0 ≤ amount) (hd : mass amount ≤ d) :
    ∃ g, Bill δ f (Fintype.card Q - 1) d g ∧ amount ≤ g := by
  obtain ⟨x, hx⟩ := rich
  choose W t Wgood using sc.short x
  refine ⟨mean δ amount W f, ⟨Q, inferInstance, amount, W, h, hd, t, rfl⟩, ?_⟩
  intro y
  have a : 1 ≤ act δ (W y) f y := hx.trans (one_source hf (Wgood y))
  apply le_trans (le_mul_of_one_le_right (h y) a)
  exact single_le_sum (f := fun i ↦ amount i * act δ (W i) f y)
    (fun i _ ↦ mul_nonneg (h i) (act_nonneg δ (W i) hf y)) (mem_univ _)

omit [DecidableEq Q] in
theorem excess (bound : ∀ S : Finset Q, ∑ x ∈ S, (h x - g x) ≤ d) :
    mass (fun x ↦ max (h x - g x) 0) ≤ d := by
  classical
  have a := bound (univ.filter fun x ↦ 0 < h x - g x)
  rw [sum_filter] at a
  unfold mass
  convert a using 1
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with b
  · exact max_eq_left b.le
  · exact max_eq_right (le_of_not_gt b)

/-- A single law on prepends pays for the whole state set in expectation.
The second side may use auxiliary short paths. -/
def Reserves (δ : A → Q → Q) (L : ℕ) (g : Q → ℝ) : Prop :=
  ∃ (u : List A) (I : Type uQ) (_ : Fintype I) (p : I → ℝ) (W : I → List A),
    Law p ∧ (∀ i, (u ++ W i).length ≤ L) ∧ mean δ p W (ones (out δ u)) ≤ g

theorem reserve_from (sc : TransitiveAction δ) (hf : 0 ≤ f) (rich : ∃ x, 1 ≤ f x)
    (hb : 0 ≤ b) (large : Fintype.card Q - 1 ≤ L)
    (m : Spread δ (ones (out δ u) - b • f) L d) :
    ∃ g, Bill δ f (u.length + L) (b+d) g ∧ Reserves δ (u.length + L) g := by
  obtain ⟨J, _, p, W, hp, t, small⟩ := m
  let r : Q → ℝ := mean δ p W (ones (out δ u))
  let s : Q → ℝ := b • mean δ p W f
  have bd : mass (fun x ↦ max (r x - s x) 0) ≤ d := by
    apply excess
    intro S
    specialize small S
    rw [mean_sub, mean_smul] at small
    exact small
  obtain ⟨h, bh, cover⟩ := spot sc hf rich _ (fun x ↦ le_max_right _ _) bd
  have ts : Bill δ f (L) 1 (mean δ p W f) :=
    ⟨J, inferInstance, p, W, hp.1, hp.2.le, t, rfl⟩
  have bs : Bill δ f (L) b s := by
    simpa only [mul_one] using ts.scale hb
  refine ⟨s+h, (bs.add (bh.relax large le_rfl)).relax (Nat.le_add_left _ _) le_rfl,
    u, J, inferInstance, p, W, hp, fun i ↦ ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add_left (t i) _
  intro x
  change r x ≤ s x + h x
  rw [add_comm, ← sub_le_iff_le_add]
  exact (le_max_left _ _).trans (cover x)

theorem reserve [Nonempty Q] (sc : TransitiveAction δ) (hf : 0 ≤ f) (rich : ∃ x, 1 ≤ f x)
    (hb : 0 ≤ b) (hd : 0 < d) (long : 1 ≤ j)
    (gap : (Fintype.card Q:ℝ)*d ≤ b * mass f - Fintype.card Q)
    (steps : (Fintype.card Q:ℝ) ≤ d + j*(d/2)) :
    ∃ g, Bill δ f (j*(Fintype.card Q - 1)) (b+d) g ∧
      Reserves δ (j*(Fintype.card Q - 1)) g := by
  have m := mixing sc (smul_nonneg hb hf) (ones_nonneg (out δ []))
    hd le_rfl (k:=j) (by simpa [mass_smul, mass_ones, out, go_nil] using gap)
    (by simpa [mass_ones, out, go_nil] using steps)
  simpa only [List.length_nil, zero_add] using
    reserve_from sc hf rich hb (Nat.le_mul_of_pos_left _ long) m

end Shade

end Cerny184
