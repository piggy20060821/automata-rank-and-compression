/-
Copyright (c) 2026 Xinping Su. Licensed under CC BY 4.0.
Authors: Xinping Su
-/
module

public import ShortNames

/-!
# Shortest reset lengths and the fractional objective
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

def Sync (δ : A → Q → Q) : Prop := ∃ v, (out δ v).card = 1

def shortest (δ : A → Q → Q) : ℕ :=
  sInf {m : ℕ | ∃ v, (out δ v).card = 1 ∧ v.length = m}

theorem Sync.short (s : Sync δ) : ∃ v, (out δ v).card = 1 ∧ v.length = shortest δ := by
  obtain ⟨v,hv⟩ := s
  exact Nat.sInf_mem (s:={m : ℕ | ∃ u, (out δ u).card = 1 ∧ u.length = m}) ⟨_,v,hv,rfl⟩

theorem shortest_le {v : List A} (h : (out δ v).card = 1) :
    shortest δ ≤ v.length :=
  Nat.sInf_le (s:={m : ℕ | ∃ u, (out δ u).card = 1 ∧ u.length = m}) ⟨v,h,rfl⟩

def prices (δ : A → Q → Q) (k : ℕ) : Set ℝ :=
  {c | ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (w : I → List A),
    Joint δ k p w ∧ c = bill p w}

def cost (δ : A → Q → Q) (k : ℕ) := sInf (prices δ k)

omit [Fintype Q] in
theorem feasible (h : Joint δ k p w) : bill p w ∈ prices δ k :=
  ⟨I,inferInstance,p,w,h,rfl⟩

theorem Sync.feasible (s : Sync δ) (k : ℕ) : (shortest δ:ℝ) ∈ prices δ k := by
  obtain ⟨u,hu,eq⟩ := s.short
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ u,⟨fun _ ↦ zero_le_one,?_⟩,?_⟩
  · intro S sp _
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    have le := card_le_card (go_sub δ S u)
    have pos : 0 < (go δ S u).card := card_pos.mpr ⟨_,run_mem hx ..⟩
    have e : (go δ S u).card = 1 := by omega
    simp only [e,↓reduceIte,mul_one]
    simp
  simp [bill,eq]

omit [Fintype Q] in
theorem cost_le {c : ℝ} (h : c ∈ prices δ k) : cost δ k ≤ c := by
  refine csInf_le ⟨0,?_⟩ h
  rintro _ ⟨J,f,a,v,g,rfl⟩
  exact bill_nn g.1 v

theorem one_le_bill (h : Joint δ k p w) (hk : 2 ≤ k) (n2 : 2 ≤ Fintype.card Q) :
    1 ≤ bill p w := by
  obtain ⟨S,_,two⟩ := exists_superset_card_eq (s:=(∅:Finset Q)) (by simp) n2
  refine (h.2 S two.ge (two.le.trans hk)).trans
    (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (h.1 i))
  cases w i with
  | nil => simp [two]
  | cons a v =>
    split
    · exact_mod_cast (by simp : 1 ≤ (a::v).length)
    exact Nat.cast_nonneg _

theorem cost_bounds (s : Sync δ) (hk : 2 ≤ k) (n2 : 2 ≤ Fintype.card Q) :
    1 ≤ cost δ k ∧ cost δ k ≤ shortest δ := by
  refine ⟨le_csInf ⟨_,s.feasible k⟩ ?_,cost_le (s.feasible k)⟩
  rintro _ ⟨J,f,a,v,g,rfl⟩
  exact one_le_bill g hk n2

theorem cost_mono (s : Sync δ) {m : ℕ} (km : k ≤ m) : cost δ k ≤ cost δ m := by
  refine le_csInf ⟨_,s.feasible m⟩ ?_
  rintro _ ⟨J,f,a,v,g,rfl⟩
  exact cost_le (feasible (δ:=δ) (w:=v) (p:=a)
    ⟨g.1,fun S sp sk ↦ g.2 S sp (sk.trans km)⟩)

end Limit
end Cerny195
