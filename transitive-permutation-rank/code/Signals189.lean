/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cells189

/-!
# The signed equation of every fully matched component
-/

@[expose] public section

noncomputable section

namespace Cerny189.Follow

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149 Cerny174 Cerny174.Events
open scoped Classical
open Cerny188.Charts Module

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq A]
    {δ : A → Q → Q} {R : Finset Q} {t u v w z : List A}
    {L U : Finset (List A)} {n B e h k K : ℕ} {θ : ℝ} {σ : Q → Fin K → Bool}
    {G S P E X : Finset Q} {x y b : Q} {m s j : ℕ} {p : List A}


def wave (σ : Q → Fin K → Bool) (i : Fin K) (S : Finset Q) (x : Q) : ℝ :=
  if x ∈ S then if σ x i then 1 else -1 else 0

omit [Fintype Q] [DecidableEq A] in
theorem wave_ne (σ : Q → Fin K → Bool) (i : Fin K) (S : Finset Q) (x : Q) :
    wave σ i S x ≠ 0 ↔ x ∈ S := by
  unfold wave
  split_ifs <;> simp_all

omit [DecidableEq A] in
theorem Face.silent (F : Face δ z L G S) (ok : chart δ z L G σ) (i : Fin K) :
    Follow.silent δ z L [] (wave σ i S) := by
  intro v hv y
  rw [read_val]
  by_cases here : ∃ x ∈ S, run δ (v++z) x = y
  · obtain ⟨x,hx,rfl⟩ := here
    obtain ⟨b,hb,ne,eq⟩ := F.mate x hx v hv
    have opp := ok v hv _ (F.sub hx) _ (F.sub hb) ne eq i
    rw [sum_eq_add x b ne _ (by simp) (by simp)]
    · cases a : σ x i <;> cases c : σ b i <;> simp [col,wave,hx,hb,eq,a,c] at opp ⊢
    intro r _ different
    by_cases rS : r ∈ S
    · have nr : run δ (v++z) r ≠ run δ (v++z) x :=
        fun re ↦ different.2 (unique (ok v hv) i (F.sub hx) (F.sub rS) (F.sub hb)
          different.1.symm ne re.symm eq)
      simp [col,nr]
    simp [wave,rS]
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · have ne : run δ (v++z) x ≠ y := fun p ↦ here ⟨x,hx,p⟩
    simp [col,ne]
  simp [wave,hx]

variable {f : Q → ℝ}

omit [DecidableEq A] in
theorem silent.partner (quiet : silent δ z L t f)
    (nonzero : f x ≠ 0) (hv : v ∈ L) :
    ∃ y, f y ≠ 0 ∧ x ≠ y ∧ run δ (t++(v++z)) x = run δ (t++(v++z)) y := by
  have eq := quiet v hv (run δ (v++z) (run δ t x))
  rw [read_val] at eq
  by_contra absent
  rw [sum_eq_single_of_mem x (mem_univ x)] at eq
  · simp [col,nonzero] at eq
  intro y _ ne
  by_cases zf : f y = 0
  · rw [zf,zero_mul]
  have diff : run δ (v++z) (run δ t y) ≠ run δ (v++z) (run δ t x) := by
    intro e
    exact absent ⟨y,zf,ne.symm,by rw [run_cat]; exact e.symm⟩
  simp [col,diff]

omit [DecidableEq A] in
theorem move_read (δ : A → Q → Q) (u : List A) (f g : Q → ℝ) :
    read δ [] (act δ u f) g = read δ u f g := by
  simp only [read_val,run_nil,act_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [DecidableEq A] in
theorem silent.move (quiet : silent δ z L t f) :
    silent δ z L [] (act δ t f) := fun v hv y ↦
  (move_read δ t f (col δ z (v,y))).trans (quiet v hv y)

def bearing (f : Q → ℝ) := univ.filter fun x ↦ f x ≠ 0

omit [DecidableEq Q] [DecidableEq A] in
theorem mem_bearing : x ∈ bearing f ↔ f x ≠ 0 := by simp [bearing]

omit [DecidableEq A] in
theorem silent.face (quiet : silent δ z L [] f) (sub : bearing f ⊆ G) :
    Face δ z L G (bearing f) := by
  refine ⟨sub,?_⟩
  intro x hx v hv
  obtain ⟨y,hy,ne,eq⟩ := quiet.partner (mem_bearing.mp hx) hv
  exact ⟨y,mem_bearing.mpr hy,ne,eq⟩

end Cerny189.Follow
