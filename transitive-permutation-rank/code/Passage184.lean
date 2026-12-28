/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import EveryPoint184
public import SplitLaw174

/-!
# Completing two disjoint parts by one paid continuation
-/

@[expose] public section

noncomputable section

namespace Cerny184

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149
open scoped Classical

open Cerny174 Cerny174.Events

namespace Fill
universe uQ uA
variable {Q : Type uQ} {A : Type uA} {I : Type uQ}
    [Fintype Q] [DecidableEq Q] [Fintype I] {δ : A → Q → Q}
    {f g h G w : Q → ℝ} {p : I → ℝ} {W : I → List A}
    {u v : List A} {L T k j : ℕ} {d b c B a γ θ ρ ε : ℝ} {x : Q}
    {X R S : Finset Q} {Y : I → Finset Q}
    {J : Type uQ} [Fintype J] {q : J → ℝ} {Z : J → Finset Q}
variable {U V : Finset Q} {η α κ : ℝ}

def paired (R U V : Finset Q) : ℝ := R.card + ((U ∩ V).card:ℝ)

def Split (δ : A → Q → Q) (R : Finset Q) (γ : ℝ) : Prop :=
  ∃ U V : Finset Q, U ∪ V = R ∧ Disjoint U V ∧
    ∀ w : List A, lost δ w U + lost δ w V ≤ γ*w.length

omit [Fintype Q] in
theorem pair_lower_bound (hu : U ⊆ R) (hv : V ⊆ R) :
    (U.card:ℝ) + V.card ≤ paired R U V := by
  have a := card_le_card (union_subset hu hv)
  have b := card_union_add_card_inter U V
  unfold paired
  exact_mod_cast (by omega : U.card + V.card ≤ R.card + (U ∩ V).card)

omit [Fintype Q] in
theorem pair_cover (δ : A → Q → Q) (w : List A) (hu : U ⊆ R) (hv : V ⊆ R) :
    lost δ w (R \ V) + lost δ w V ≤
      paired R U V - paired (go δ R w) (go δ U w) (go δ V w) := by
  have union : go δ (R \ V) w ∪ go δ V w = go δ R w := by
    have e : go δ (R \ V) w ∪ go δ V w = go δ (R \ V ∪ V) w := (image_union ..).symm
    rw [e, sdiff_union_of_subset hv]
  have contain : go δ U w ∩ go δ V w ⊆
      go δ (U ∩ V) w ∪ (go δ (R \ V) w ∩ go δ V w) := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_go.mp a
    by_cases m : y ∈ V
    · exact mem_union_left _ (run_mem (mem_inter.mpr ⟨hy,m⟩) ..)
    · exact mem_union_right _ (mem_inter.mpr ⟨run_mem (mem_sdiff.mpr ⟨hu hy,m⟩) ..,b⟩)
  have e := (card_le_card contain).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (go_le δ (U ∩ V) w) _))
  have f := card_union_add_card_inter (go δ (R \ V) w) (go δ V w)
  rw [union] at f
  have i := card_sdiff_of_subset hv
  have j : (R \ V).card + V.card = R.card := by have := card_le_card hv; omega
  unfold lost paired
  have ej : (((R \ V).card):ℝ)+V.card = R.card := by exact_mod_cast j
  have ef : ((go δ R w).card:ℝ) + (go δ (R \ V) w ∩ go δ V w).card =
      (go δ (R \ V) w).card + ((go δ V w).card:ℝ) := by exact_mod_cast f
  have ee : ((go δ U w ∩ go δ V w).card:ℝ) ≤
      (U ∩ V).card + ((go δ (R \ V) w ∩ go δ V w).card:ℝ) := by exact_mod_cast e
  linarith only [ej, ef, ee]

theorem partition (hu : U ⊆ R) (hv : V ⊆ R) (d : Disjoint U V)
    (hc : 0 ≤ κ)
    (cost : ∀ w : List A, lost δ w U + lost δ w V ≤ γ*w.length) :
    ∃ v : List A, (κ-γ)*v.length ≤ (R.card:ℝ)-U.card-V.card ∧ Split δ (go δ R v) κ := by
  obtain ⟨v, opt⟩ := cheapest (fun v ↦ (go δ R v,go δ U v,go δ V v))
    (fun t ↦ paired t.1 t.2.1 t.2.2) hc
  have su := go_mono δ hu v
  have sv := go_mono δ hv v
  refine ⟨v, ?_, go δ R v \ go δ V v, go δ V v, sdiff_union_of_subset sv,
    disjoint_left.mpr (fun x hx ↦ (mem_sdiff.mp hx).2), ?_⟩
  · have base : paired R U V = R.card := by
      simp only [paired, disjoint_iff_inter_eq_empty.mp d, card_empty, Nat.cast_zero, add_zero]
    have h := opt []
    simp only [go_nil, base, List.length_nil,Nat.cast_zero,mul_zero,add_zero] at h
    specialize cost v
    unfold lost at cost
    linarith only [h, cost, pair_lower_bound su sv]
  · intro w
    have h := opt (v++w)
    simp only [go_append,List.length_append,Nat.cast_add] at h
    exact le_trans (pair_cover δ w su sv) (by linarith only [h])

theorem Flat.partition (h : Flat δ R a θ) (hc : 0 ≤ κ)
    (small : (2*(j:ℝ)+1)*(1-2*a+2*η) < 1) (ha : 0 ≤ α) (hn : α^j*R.card < 1)
    (he : 0 < η) :
    ∃ v : List A, (κ-θ/η)*v.length ≤ (1-α)*R.card ∧ Split δ (go δ R v) κ := by
  obtain ⟨_, _, p, Y, hp, _, marg, st⟩ := h
  obtain ⟨U,V,hu,hv,d,m,_,_,c⟩ :=
    split_card st hp (fun i hi ↦ (marg i hi).ge) small ha hn he
  have cost (w : List A) : lost δ w U + lost δ w V ≤ θ/η * w.length := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
    exact c w
  obtain ⟨v, tv, sp⟩ := Fill.partition hu hv d hc cost
  exact ⟨v,by linarith only [tv,m],sp⟩

end Fill

end Cerny184
