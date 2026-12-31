/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import PairBranch179

/-!
# True-image consequences of a balanced pair and unique backward transport
-/

@[expose] public section

noncomputable section

namespace Cerny179.Priced

open Finset
open scoped Classical

open Cerny104 Cerny105 Cerny110 Cerny123 Cerny124

open Cerny177 Cerny177.Waves
universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {y z i j : Q} {b : A} {u v w t p : List A} {B : Finset Q}
    {x β r e : ℝ} {f g : Q → ℝ} {K L H M n h : ℕ} {T ε : ℝ} {P : Finset ℕ}

open Function

theorem Balanced.symm (h : Balanced δ f L e i j) : Balanced δ f L e j i := by
  intro u lu
  rw [abs_sub_comm]
  exact h u lu

theorem one_predecessor (δ : A → Q → Q) (w : List A)
    (one : ∀ z, run δ w z = y ↔ z = i) (g : Q → ℝ) : act δ w g y = g i := by
  rw [act_apply,sum_eq_single_of_mem i (mem_univ _)]
  · exact ite_eq_left ((one _).mpr rfl)
  intro z _ ne
  exact ite_eq_right (fun h ↦ ne ((one _).mp h))

theorem Balanced.pull (h : Balanced δ f H e y z)
    (left : ∀ x, run δ w x = y ↔ x = i) (right : ∀ x, run δ w x = z ↔ x = j)
    (pay : L+w.length ≤ H) : Balanced δ f L e i j := by
  intro u mu
  have q := h (u++w) (by rw [List.length_append]; omega)
  rw [act_cat,one_predecessor δ w left,one_predecessor δ w right] at q
  exact q

theorem Balanced.hit (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (pay : w.length+Fintype.card Q ≤ L)
    (yes : i ∈ out δ w) : j ∈ out δ w := by
  by_contra no
  obtain ⟨z,_,hz⟩ := mem_go.mp yes
  obtain ⟨u,lu,large⟩ := route sc nn mf z
  have a := (abs_le.mp (h (u++w) (by rw [List.length_append]; omega))).2
  rw [act_cat] at a
  have zero : act δ w (act δ u f) j = 0 := by
    rw [act_apply]
    apply sum_eq_zero
    exact fun x _ ↦ ite_eq_right (fun hx ↦ no (mem_go.mpr ⟨x,mem_univ _,hx⟩))
  rw [zero,sub_zero,act_apply] at a
  have b := single_le_sum (s := univ) (f := fun x ↦
    if run δ w x = i then act δ u f x else 0) (fun x _ ↦ by
      split
      · exact act_nonneg δ u nn x
      exact le_rfl) (mem_univ z)
  rw [ite_eq_left hz] at b
  exact tiny.not_ge (large.trans (b.trans a))

theorem Balanced.presence (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (pay : w.length+Fintype.card Q ≤ L) :
    i ∈ out δ w ↔ j ∈ out δ w :=
  ⟨h.hit sc nn mf tiny pay,h.symm.hit sc nn mf tiny pay⟩

omit [DecidableEq Q] in
theorem Alone.preimage (single : Alone δ b i)
    (ci : i ∈ periodicPts (δ b)) (m : ℕ) {x : Q}
    (eq : (δ b)^[m] x = (δ b)^[m] i) : x = i := by
  have hi : ret (δ b) i = i := clock_fixes _ ci
  apply single
  apply ((bijOn_periodicPts (δ b)).iterate m).injOn (ret_periodic _ _) ci
  rw [ret_comm,eq,← ret_comm,hi]

/-- A short image omitting the two cyclic labels and no others cannot
move only one of the two missing labels back into the pair. -/
theorem Balanced.cycle_block (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (ne : i ≠ j)
    (ci : i ∈ periodicPts (δ b)) (cj : j ∈ periodicPts (δ b))
    (single : Alone δ b i) (expose : univ \ out δ w = {i,j}) (m : ℕ)
    (pay : w.length+m+Fintype.card Q ≤ L)
    (touch : (δ b)^[m] i ∈ ({i,j} : Finset Q)) :
    (δ b)^[m] j ∈ ({i,j} : Finset Q) := by
  have hidden : (δ b)^[m] i ∉ out δ (w++List.replicate m b) := by
    intro mem
    obtain ⟨x,_,hx⟩ := mem_go.mp mem
    rw [run_cat,comp_apply,reps] at hx
    have hit : i ∈ out δ w := mem_go.mpr ⟨x,mem_univ _,single.preimage ci m hx⟩
    have no : i ∈ univ \ out δ w := by rw [expose]; simp
    exact (mem_sdiff.mp no).2 hit
  have toggled := h.presence (w:=w++List.replicate m b) sc nn mf tiny
    (by rw [List.length_append,List.length_replicate]; exact pay)
  have both : ∀ z ∈ ({i,j} : Finset Q), z ∉ out δ (w++List.replicate m b) := by
    simp only [mem_insert,mem_singleton] at touch ⊢
    rcases touch with eq | eq <;> rw [eq] at hidden
    · rintro z (rfl | rfl)
      · exact hidden
      exact fun k ↦ hidden (toggled.mpr k)
    rintro z (rfl | rfl)
    · exact fun k ↦ hidden (toggled.mp k)
    exact hidden
  have source (z : Q) (cy : z ∈ periodicPts (δ b)) (mem : z ∈ ({i,j} : Finset Q)) :
      z = (δ b)^[m] i ∨ z = (δ b)^[m] j := by
    obtain ⟨a,_,ha⟩ := ((bijOn_periodicPts (δ b)).iterate m).surjOn cy
    have absent : a ∉ out δ w := by
      intro yes
      obtain ⟨x,_,hx⟩ := mem_go.mp yes
      apply both z mem
      exact mem_go.mpr ⟨x,mem_univ _,by rw [run_cat,comp_apply,reps,hx,ha]⟩
    have ma : a ∈ univ \ out δ w := mem_sdiff.mpr ⟨mem_univ _,absent⟩
    rw [expose,mem_insert,mem_singleton] at ma
    rcases ma with rfl | rfl
    · exact Or.inl ha.symm
    exact Or.inr ha.symm
  rcases source i ci (by simp) with a|a
  · rcases source j cj (by simp) with c|c
    · exact (ne (a.trans c.symm)).elim
    rw [← c]
    simp
  rw [← a]
  simp

#print axioms Balanced.pull
#print axioms Balanced.presence
#print axioms Balanced.cycle_block

theorem Balanced.period_le (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (ne : i ≠ j)
    (ci : i ∈ periodicPts (δ b)) (cj : j ∈ periodicPts (δ b))
    (single : Alone δ b i) (expose : univ \ out δ w = {i,j})
    (pay : w.length+2*Fintype.card Q ≤ L) :
    minimalPeriod (δ b) j ≤ minimalPeriod (δ b) i := by
  let m := minimalPeriod (δ b) i
  have lm : m ≤ Fintype.card Q := minimalPeriod_le_card
  have back : (δ b)^[m] i = i := iterate_minimalPeriod
  have hit := h.cycle_block sc nn mf tiny ne ci cj single expose m (by omega)
    (by rw [back]; simp)
  rw [mem_insert,mem_singleton] at hit
  apply IsPeriodicPt.minimalPeriod_le (minimalPeriod_pos_of_mem_periodicPts ci)
  exact hit.resolve_left fun eq ↦ ne
    (((bijOn_periodicPts (δ b)).iterate m).injOn ci cj (back.trans eq.symm))

theorem Balanced.equal_periods (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (ne : i ≠ j)
    (ci : i ∈ periodicPts (δ b)) (cj : j ∈ periodicPts (δ b))
    (ai : Alone δ b i) (aj : Alone δ b j) (expose : univ \ out δ w = {i,j})
    (pay : w.length+2*Fintype.card Q ≤ L) :
    minimalPeriod (δ b) i = minimalPeriod (δ b) j := by
  have rev : univ \ out δ w = {j,i} := expose.trans (pair_comm _ _)
  exact le_antisymm (h.symm.period_le sc nn mf tiny ne.symm cj ci aj rev pay)
    (h.period_le sc nn mf tiny ne ci cj ai expose pay)

theorem Balanced.swap (h : Balanced δ f L e i j)
    (sc : TransitiveAction δ) (nn : 0 ≤ f) (mf : β*Fintype.card Q ≤ mass f)
    (tiny : e < β) (ne : i ≠ j)
    (ci : i ∈ periodicPts (δ b)) (cj : j ∈ periodicPts (δ b))
    (single : Alone δ b i) (expose : univ \ out δ w = {i,j})
    (pay : w.length+2*Fintype.card Q ≤ L)
    (m : ℕ) (step : (δ b)^[m] i = j) :
    (δ b)^[m] j = i := by
  let d := m % minimalPeriod (δ b) i
  have ld : d < Fintype.card Q :=
    (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts ci)).trans_le minimalPeriod_le_card
  have q : (δ b)^[d] i = j := by unfold d; rwa [iterate_mod_minimalPeriod_eq]
  have hit := h.cycle_block sc nn mf tiny ne ci cj single expose d (by omega)
    (by rw [q]; simp)
  rw [mem_insert,mem_singleton] at hit
  have per : minimalPeriod (δ b) j = minimalPeriod (δ b) i := by
    rw [← step,minimalPeriod_apply_iterate ci]
  rw [← iterate_mod_minimalPeriod_eq,per]
  exact hit.resolve_right fun eq ↦ ne
    (((bijOn_periodicPts (δ b)).iterate d).injOn ci cj (q.trans eq.symm))

#print axioms Balanced.equal_periods
#print axioms Balanced.swap

end Cerny179.Priced
