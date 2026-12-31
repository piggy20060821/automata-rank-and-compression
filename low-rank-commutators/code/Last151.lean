/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Terminal151

/-!
# From the last transient layer to a cyclic obstruction
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


open Function
variable {z₀ : Q}

theorem Panel.end_swap (a : Panel (Seen δ S T) x p y z) :
    Panel (Seen δ S T) x p z y :=
  ⟨a.distinct.last,a.apart,fun _ c m h ↦ a.other c h m,fun _ c ↦ (a.cross c).trans or_comm⟩

theorem Rect.exchange (r : Rect δ S x p y q) (s : Separates δ S T)
    (m : MeetBy δ L x p) : MeetBy δ L y q := by
  obtain ⟨w,l,e⟩ := m
  have t := (r.act w).same s e
  exact ⟨w,l,t.1.symm.trans t.2⟩

theorem Tail.diff (t : Tail δ S a w x y p q) : x ≠ y := by
  rcases t.folds with e|e
  · exact e.four.xp
  exact e.four.xz

theorem Tail.rest (t : Tail δ S a w x y p q) (b : Window δ S N T)
    (m : i ∈ out δ w) (l : x ≠ i) (r : i ≠ y) : i ∈ out δ (a::w) := by
  by_contra e
  exact (two_lost (left_sub _ [a] w) (b.loss.left a w) t.x_in t.x_out t.y_in t.y_out
    t.diff m e).elim l.symm r

theorem Tail.side (t : Tail δ S a w x y p q) (b : Window δ S N T)
    (m : w.length ≤ N) (nl : L+(Fintype.card Q-1) ≤ T)
    (s : Setup δ S v z₀ N T D) (h : MeetBy δ L x y) :
    ∃ i j, i ∈ periodicPts (δ a) ∧ j ∈ periodicPts (δ a) ∧
      Panel (Seen δ S T) x j y i ∧ Folds δ S a x q p y := by
  have old := b.whole w m
  obtain ⟨g,d,ne,e⟩ := residual b old.lift old.patch t.x_in t.x_out
  obtain ⟨j,mj,i,mi,k,mk,panel⟩ := b.missing m a t.x_in t.x_out
  have jy : j ≠ y := by
    rintro rfl
    exact s.no_close panel nl h
  have ej := t.rest b mj panel.distinct.xp jy
  have alt : k = y ∨ i = y := by
    by_contra! nn
    have eq := panel.rect b.deep _ d
    rw [e _ ej,e _ (t.rest b mi panel.distinct.xy nn.2),
      e _ (t.rest b mk panel.distinct.xz nn.1)] at eq
    exact ne (by simpa using eq)
  obtain ⟨i,ci,seen⟩ :
      ∃ i ∈ out δ (a::w), Panel (Seen δ S T) x j y i := by
    rcases alt with rfl|rfl
    · exact ⟨i,t.rest b mi panel.distinct.xy panel.distinct.yz,panel.end_swap⟩
    exact ⟨k,t.rest b mk panel.distinct.xz panel.distinct.yz.symm,panel⟩
  refine ⟨i,j,(t.endset _).mp ci,(t.endset _).mp ej,seen,?_⟩
  rcases t.folds with f|f
  · have eq₁ := f.rect _ d
    have eq₂ := seen.rect b.deep _ d
    rw [e _ ((t.endset _).mpr t.p_cyc),e _ ((t.endset _).mpr t.q_cyc)] at eq₁
    rw [e _ ej,e _ ci] at eq₂
    exact (ne (by linarith)).elim
  exact f

theorem Setup.tail_block (s : Setup δ S v z₀ N T D) (t : Tail δ S a w x y p q)
    (m : w.length ≤ N) (lim : Fintype.card Q ^ 5 ≤ h^3)
    (nl : Fintype.card Q + h + (D+v.length) ≤ T)
    (c : MeetBy δ (D+v.length) x y) (c' : MeetBy δ (D+v.length) x q) : False := by
  have size : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  obtain ⟨i,j,ci,cj,panel,k⟩ := t.side s.win m (by omega) s c
  have hard := s.no_close panel (L:=1+(h+(D+v.length))) (by omega)
  have deny : ¬ MeetBy δ (D+v.length) x j := fun l ↦ hard (l.extend (by omega))
  have jq : j ≠ q := by
    rintro rfl
    exact deny c'
  have l : SameDiff δ S x y i j := ⟨t.diff,panel.rect s.win.deep⟩
  have r : SameDiff δ S x y p q := ⟨t.diff,k.rect.right⟩
  have g := r.trans l s.sep
  have f := l.trans r s.sep
  have pin : p ≠ i := fun h ↦ jq (g.rect.right.cancel s.sep h)
  have yq : y ≠ q := k.four.pz.symm
  have choose := s.matching (l.swap s.sep) f yq
  have cheap : MeetBy δ (D+v.length) p j := by
    rcases choose with d|d
    · exact (deny (l.rect.flip.exchange s.sep d.swap)).elim
    exact g.rect.flip.exchange s.sep d.swap
  have late := s.cyclic g.rect t.p_cyc cj t.q_cyc ci g.ne pin cheap lim
  rw [← k.one] at late
  exact hard (MeetBy.before (w:=[a]) late (by simp))

#print axioms Setup.tail_block

end Cerny151
