/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Cut157
public import GaugeActivation157
public import BlockFinish157
public import WindowPick156

/-!
# Selecting both time budgets on a single band
-/

@[expose] public section

noncomputable section

namespace Cerny157

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154
open scoped Classical
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W B Y X S : Finset Q} {a b x y z : Q} {u p v q w : List A}
    {h j k L H M U t s c d n r m i T l g J K : ℕ}
open Cerny156.Rigid Cerny156.Reserve Cerny156.Book Cerny156.Crossing
open Cerny157.Block
variable {F : Finset Q} {e b₀ m₀ a₀ t₀ r₀ ρ κ N P D V : ℕ}

theorem maximal_safe (δ : A → Q → Q) (h L t : ℕ) :
    ∃ X : Finset Q, SafeSet δ h L t X ∧
      ∀ Y : Finset Q, SafeSet δ h L t Y → Y.card ≤ X.card := by
  let D := (univ : Finset Q).powerset.filter (SafeSet δ h L t)
  have nz : D.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [SafeSet]⟩⟩
  obtain ⟨X,i,a⟩ := exists_max_image D card nz
  exact ⟨X,(mem_filter.mp i).2,fun Y f ↦ a Y (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),f⟩)⟩

/-- The time for guaranteed presence and the conflict price both move
forwards. Both changes are paid by the same decrease in cardinality. -/
theorem two_times (δ : A → Q → Q) (h L l D : ℕ)
    (many : Fintype.card Q < m*(k+1)) :
    ∃ i X, l ≤ i ∧ i+D ≤ l + m*D ∧ SafeSet δ (h+(i+D)) L (i+D) X ∧
      ∀ Y, SafeSet δ (h+i) L i Y → Y.card ≤ X.card+k := by
  choose X s bound using fun i ↦ maximal_safe δ (h+i) L i
  obtain ⟨i,a,b,c⟩ := Cerny156.Redirect.calm (fun i ↦ (X i).card)
    (t:=l) (gap:=D) (card_le_univ _) many
  exact ⟨i,X (i+D),a,b,s _,fun Y f ↦ (bound _ Y f).trans c⟩

omit [Fintype Q] [DecidableEq Q] in
theorem window_raise (win : Window δ 𝒞 h L) (hh : h ≤ H)
    (req : ∀ ⦃I⦄, 𝒞 I → Required δ I (H+L)) : Window δ 𝒞 H L := by
  refine ⟨req,fun _ m ↦ win.rigid ?_⟩
  exact fun p pl ↦ m p (pl.trans hh)

theorem hold_lower (pin : Held δ H v x) (hh : h ≤ H) : Held δ h v x :=
  fun _ p ↦ pin _ (p.trans hh)

/-- The new points cost real input length, but their sources are
recovered only at the last cut. -/
theorem expensive_many (sc : TransitiveAction δ)
    (win : Window δ 𝒞 h L) (must : holds δ W (2 * Fintype.card Q))
    (nw : W.Nonempty) (tri : Block.NoTri δ h L M W)
    (hit : Required δ F (H+L)) (two : F ∩ out δ q = {a,b})
    (avoid : ∃ s : List A, Disjoint F (out δ (s ++ q)))
    (coal : ∀ x ∈ F, ∀ y ∈ F, run δ p x = run δ p y)
    (clear : ∀ z, ¬ Mutual δ H L T z z) (safe : SafeSet δ H L T X)
    (kq : Fintype.card Q - 1 + q.length ≤ k)
    (room : v.length + j*k + p.length ≤ t)
    (hh : h + 2 * Fintype.card Q ≤ H) (tl : t + 2 * Fintype.card Q ≤ T)
    (price : t + L ≤ T + M) :
    ∃ w Y, w.length ≤ j*k ∧ Y.card = X.card+j ∧ Block.Apart δ h L t (v ++ w) Y := by
  obtain ⟨same,init⟩ := Block.start win (by omega) (w:=v) (by omega) safe
  obtain ⟨w,Y,cost,cnt,r⟩ := Pack.repeat win (by omega) hit init two avoid coal kq
    (j:=j) (by omega) clear
  rw [same] at cnt
  exact ⟨w,Y,cost,cnt,r.apart win tri sc nw must hh tl price
    (by rw [List.length_append]; omega)⟩

#print axioms two_times
#print axioms expensive_many

end Cerny157
