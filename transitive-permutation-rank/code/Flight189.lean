/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Healthy189

/-!
# A single deleted set for all signed transports and endpoint controls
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


def bill189 (B h k e d : ℕ) (θ a : ℝ) : ℝ :=
  2*e + ((h*(h+1)^k : ℕ) : ℝ) * (θ * (B + k*B + d : ℕ)) +
    h * (3 * θ * (B + d : ℕ) + 2*a)

/-- All conclusions of this certificate hold at once, including for any later choice
of a subset avoiding E and any signed row supported on such a subset. -/
structure Flight (δ : A → Q → Q) (z : List A) (L U : Finset (List A))
    (R G E : Finset Q) (σ : Q → Fin K → Bool) : Prop where
  send : ∀ f, (∀ x, f x ≠ 0 → x ∈ R ∧ x ∉ E) → silent δ z L [] f →
    ∀ u ∈ U, silent δ z L u f
  safe : ∀ x ∈ R, x ∉ E → ∀ u ∈ U, x ∉ outside δ z R σ G u

theorem Library.flight (lib : Library δ z B h k e L)
    (ok : paid δ R σ θ) (pos : 0 < K) (nn : 0 ≤ θ) (mv : menu B h U) (G : Finset Q) :
    ∃ E, (E.card : ℝ) ≤ bill189 B h k e z.length θ (R \ G).card ∧
      Flight δ z L U R G E σ := by
  obtain ⟨T,d⟩ := lib.step U mv
  let C := visit δ z T R []
  let F := outside δ z R σ G
  let num := 3 * θ * (↑(B + z.length) : ℝ) + 2*(R \ G).card
  have few : ((U.biUnion F).card : ℝ) ≤ h*num := by
    have a := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=U) (t:=F))
    rw [Nat.cast_sum] at a
    refine a.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr mv.1) (by unfold num; positivity)))
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro u hu
    have b := Nat.cast_le (α:=ℝ) |>.mpr (outside_few δ z R σ G u ⟨0,pos⟩)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at b
    refine b.trans (add_le_add ((ok.bad_card pos _).trans ?_) le_rfl)
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
    rw [List.length_append]
    exact Nat.add_le_add_right (mv.2 u hu) _
  refine ⟨C ∪ U.biUnion F,?_,?_,?_⟩
  · have low := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le C (U.biUnion F))
    rw [Nat.cast_add] at low
    have v := lib.charge mv d ok pos nn []
    rw [List.length_nil,Nat.zero_add] at v
    exact low.trans (add_le_add v few)
  · intro f sup q u hu
    refine d.transmit ?_ q hu
    intro x hx a
    obtain ⟨m,p⟩ := sup x hx
    exact p (mem_union_left _ (mem_filter.mpr ⟨m,a⟩))
  intro x _ ne u hu a
  exact ne (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,a⟩))

omit [DecidableEq A] in
theorem Flight.wave (a : Flight δ z L U R G E σ) (ok : chart δ z L G σ)
    (i : Fin K) (sub : G ⊆ R) (F : Face δ z L G S) (clean : Disjoint S E)
    (hu : u ∈ U) : silent δ z L u (Follow.wave σ i S) := by
  refine a.send _ ?_ (F.silent ok i) _ hu
  intro x hx
  have m := (wave_ne ..).mp hx
  exact ⟨sub (F.sub m),disjoint_left.mp clean m⟩

omit [DecidableEq A] in
theorem Flight.moves (a : Flight δ z L U R G E σ) (ok : chart δ z L G σ)
    (i : Fin K) (sub : G ⊆ R) (F : Face δ z L G S) (clean : Disjoint S E)
    (hu : u ∈ U) (back : go δ R u ⊆ R) :
    Face δ z L G (bearing (act δ u (Follow.wave σ i S))) := by
  refine (a.wave ok i sub F clean hu).move.face ((carrier_sub ..).trans ?_)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_go.mp hy
  have m := sub (F.sub hx)
  exact inside m back (a.safe x m (disjoint_left.mp clean hx) _ hu)

end Cerny189.Follow
