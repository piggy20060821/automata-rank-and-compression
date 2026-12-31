/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Supported188

/-!
# Allow a cheap initial image instead of all states
-/

@[expose] public section

noncomputable section

namespace Cerny188

open Finset Cerny104 Cerny105 Cerny110
open scoped Classical

open Cerny187.Exchange

open Cerny187.Low Cerny180.Thin

open Cerny123 Cerny149 Cerny174.Events Cerny175.Grid Cerny176.Design
open Cerny177 Cerny177.Quiet Cerny177.Short Cerny180.Bridge

open Cerny177.Waves Cerny179.Mark

namespace Join

universe uQ uA
variable {Q : Type uQ} {A : Type uA} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {u v w p r z : List A} {y : Q} {m n k H : ℕ} {t a b R : List A} {c d : A} {X Y S : Finset Q}
variable {F B : Finset Q} {E : List A → List A → Prop} {x : Q}
variable {P : Finset Q} {μ : Law A} {g : List A} {L : ℕ}

theorem sure (h : Prob μ) (gone : y ∉ out δ (g++v)) :
    misses δ P (post μ g) v y = 1 := by
  rw [misses_post,misses]
  have off (w : List A) : bad (error δ (w++(g++v)) (ones P) y) = 1 := by
    have zero : act δ (w++(g++v)) (ones P) y = 0 := by
      rw [act_cat,act_apply]
      exact sum_eq_zero fun i _ ↦ ite_eq_right fun eq ↦ gone (mem_go.mpr ⟨i,mem_univ _,eq⟩)
    simp [bad,error,zero]
  simp only [off,h.fixed]

theorem live_edge (sc : TransitiveAction δ) (law : Prob μ)
    (pos : 0 < Cerny179.Mark.held δ P μ x)
    (edge : Step δ k H a b) (lim : 2*Fintype.card Q + H ≤ L)
    (hit : y ∈ out δ (a++t++v)) (miss : y ∉ out δ (b++t++v)) :
    ∃ r : Detector δ P μ x L (k+1) 2, atCut δ v y ⬝ᵥ r.row ≠ 0 := by
  obtain ⟨size,U,fac⟩ := edge
  obtain ⟨q,_,hq⟩ := mem_go.mp hit
  obtain ⟨d,short,route⟩ := short_path (sc x q)
  have cap : d.length + max a.length b.length + Fintype.card Q ≤ L := by omega
  have yes : run δ (t++v) (run δ a (run δ d x)) = y := by
    simp only [run_cat,Function.comp_apply,route] at hq ⊢
    exact hq
  have no (i : Q) : run δ (t++v) (run δ b (run δ d i)) ≠ y := by
    intro eq
    exact miss (mem_go.mpr ⟨run δ d i,mem_univ _,by
      simp only [run_cat,Function.comp_apply] at eq ⊢
      exact eq⟩)
  have vis : ∃ z, run δ v z = y := ⟨run δ (a++t) q,by
    rw [run_cat,Function.comp_apply] at hq
    exact hq⟩
  exact supply law pos (compress δ P d a b U) (by simp)
    fun _ mem ↦ factoredShows fac cap vis yes no mem

theorem prepared (sc : TransitiveAction δ)
    (cov : Cover δ (Step δ k H) (out δ g) (out δ z))
    (lg : g.length ≤ L) (lim : 2*Fintype.card Q + H ≤ L) :
    Attack δ z L (k+1) 3 := by
  intro P μ h x hx
  let I := Detector δ P μ x L (k+1) 2
  obtain ⟨U,cap,test⟩ := sublist (fun r : I ↦ r.row)
  let W := U.biUnion (fun r ↦ r.words)
  refine ⟨insert g W,?_,?_,?_⟩
  · have count : (∑ r ∈ U, r.words.card) ≤ ∑ _ ∈ U, 2 :=
      sum_le_sum fun r _ ↦ r.card
    rw [sum_const,smul_eq_mul,mul_comm] at count
    have size : W.card ≤ 2 * Fintype.card Q :=
      card_biUnion_le.trans (count.trans (Nat.mul_le_mul_left 2 cap))
    have ne : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
    exact (card_insert_le ..).trans (by omega)
  · intro a ha
    rcases mem_insert.mp ha with rfl|m
    · exact lg
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp m
    exact r.len a hr
  intro v y _ gone
  by_cases here : y ∈ out δ (g++v)
  · rw [out_append] at here gone
    obtain ⟨a,b,edge,t,light,dark⟩ := edge_witness cov here gone
    obtain ⟨r,m,det⟩ := test (atCut δ v y) (live_edge sc h hx edge lim light dark)
    obtain ⟨w,n,bound⟩ := r.witness v y det
    refine ⟨w,mem_insert_of_mem (mem_biUnion.mpr ⟨r,m,n⟩),?_⟩
    norm_num at bound ⊢
    linarith
  refine ⟨g,mem_insert_self ..,?_⟩
  rw [sure h here]
  have ub : Cerny179.Mark.held δ P μ x ≤ 1 := by
    calc
      _ ≤ μ (fun _ ↦ (1:ℝ)) := h.gen.mono (fun w ↦ by simp [ones]; split <;> simp)
      _ = 1 := h.fixed _
  push_cast
  linarith

#print axioms prepared
end Join

end Cerny188
