/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidParent156

/-!
# Strict growth after a real word, with one predecessor for all times
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

variable {m : ℕ}

/-- Independence includes the diagonal, as a convenient record that the
time remaining on each vertex is within the nonvacuous window. -/
def SafeSet (δ : A → Q → Q) (h L t : ℕ) (X : Finset Q) :=
  ∀ x ∈ X, ∀ y ∈ X, ¬ Mutual δ h L t x y

theorem clear_diagonal (sc : TransitiveAction δ) (pin : Held δ h v x)
    (time : v.length + (Fintype.card Q-1) + t ≤ L) (y : Q) :
    ¬ Mutual δ h L t y y := by
  obtain ⟨w, wl, hit⟩ := pin.route sc y
  exact fun m ↦ m.1 w (by omega) hit hit.mem

theorem merge_edge (g : Window δ 𝒞 h L) (ne : x ≠ y) (e : run δ u x = run δ u y) :
    Mutual δ h L u.length x y := by
  have m := edge.mp (clash_of_merger 𝒞 ne e le_rfl)
  exact ⟨from_clash g m.1,from_clash g m.2⟩

theorem SafeSet.keeps (safe : SafeSet δ h L t B) (g : Window δ 𝒞 h L)
    (x : Q) (ix : x ∈ B) (y : Q) (iy : y ∈ B) (ne : x ≠ y)
    (u : List A) (ul : u.length ≤ t) : run δ u x ≠ run δ u y :=
  fun eq ↦ safe x ix y iy ((merge_edge g ne eq).more ul)

theorem step_expand (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {x,y}) (non : Y.Nonempty)
    (safe : SafeSet δ h L (u.length+q.length+t) Y)
    (clear : ∀ z, ¬ Mutual δ h L t z z)
    (mx : x ∉ go δ Y (u ++ q)) (my : y ∉ go δ Y (u ++ q)) :
    ∃ z ∈ Y, ∃ c, (c = x ∨ c = y) ∧
      (insert c (go δ Y (u ++ q))).card = Y.card + 1 ∧
      SafeSet δ h L t (insert c (go δ Y (u ++ q))) ∧
      ∀ w ∈ Y, ∀ j, Mutual δ h L j (run δ (u ++ q) w) c →
        Mutual δ h L ((u ++ q).length+j) z w := by
  obtain ⟨z, iz, c, side, parent⟩ := parent_physical g use two non u
  have miss : c ∉ go δ Y (u ++ q) := by rcases side with rfl | rfl <;> assumption
  have inj : Set.InjOn (run δ (u ++ q)) ↑Y := by
    intro i ii j ij eq
    by_contra ne
    exact safe.keeps g i ii j ij ne (u ++ q) (by rw [List.length_append]; omega) eq
  have fresh (v : Q) (iv : v ∈ go δ Y (u ++ q)) (m : Mutual δ h L t v c) : False := by
    obtain ⟨w, iw, rfl⟩ := mem_go.mp iv
    have e := parent w iw t m
    rw [List.length_append] at e
    exact safe z iz w iw e
  refine ⟨z, iz, c, side, ?_, ?_, parent⟩
  · rw [card_insert_of_notMem miss, go, card_image_of_injOn inj]
  intro a ia b ib m
  rcases mem_insert.mp ia with rfl | i <;> rcases mem_insert.mp ib with rfl | j
  · exact clear _ m
  · exact fresh _ j m.flip
  · exact fresh _ i m
  · obtain ⟨e, ie, rfl⟩ := mem_go.mp i
    obtain ⟨f, jf, rfl⟩ := mem_go.mp j
    have s := m.pull
    rw [List.length_append] at s
    exact safe e ie f jf s

/-- A fixed conditional pair suffix suffices at every independent starting
set. The exceptional alternative is actual permanence, not just a horizon. -/
theorem force_growth (sc : TransitiveAction δ) (must : holds δ W U)
    (nw : W.Nonempty) (rp : 0 < r) (density : Fintype.card Q ≤ r * W.card)
    (km : 64*r ≤ k) (mn : Fintype.card Q < 2^m)
    (money : frameBudget r k (3*Fintype.card Q) ≤ U)
    (no : ∀ y, ¬ Clash δ 𝒞 (graphBudget (Fintype.card Q) k m
      (3*Fintype.card Q) p.length U) y y)
    (pair : 𝒞 {a,b})
    (coal : ∀ x ∈ B, ∀ y ∈ B, run δ p x = run δ p y)
    (lower : ∀ q : List A, q.length ≤ 2*Fintype.card Q → 2 ≤ (B ∩ out δ q).card)
    (g : Window δ 𝒞 h L) (use : 𝒞 B) :
    ∃ (q : List A) (x y : Q), q.length ≤ 2*Fintype.card Q ∧ x ≠ y ∧
       B ∩ out δ q = {x,y} ∧
       ((∀ w : List A, ¬ Disjoint B (out δ (w ++ q))) ∨
       (∀ (Y : Finset Q) (t : ℕ), Y.Nonempty → p.length ≤ t →
         SafeSet δ h L ((Fintype.card Q-1)+q.length+t) Y →
         (∀ z, ¬ Mutual δ h L t z z) →
         ∃ u : List A, u.length ≤ Fintype.card Q-1 ∧
           ∃ z ∈ Y, ∃ c, (c = x ∨ c = y) ∧
             (insert c (go δ Y (u ++ q))).card = Y.card + 1 ∧
             SafeSet δ h L t (insert c (go δ Y (u ++ q))) ∧
             ∀ w ∈ Y, ∀ j, Mutual δ h L j (run δ (u ++ q) w) c →
               Mutual δ h L ((u ++ q).length+j) z w)) := by
  obtain ⟨q,x,y,ql,xy,eq,e⟩ := binary_growth sc must nw rp density km mn money no pair coal lower
  refine ⟨q,x,y,ql,xy,eq,e.imp_right ?_⟩
  intro miss Y t ny price safe clear
  obtain ⟨u, ul, mx, my⟩ := miss Y fun a ia b ib ne w wl ↦
    safe.keeps g a ia b ib ne w (by omega)
  have late : SafeSet δ h L (u.length+q.length+t) Y :=
    fun a ia b ib m ↦ safe a ia b ib (m.more (by omega))
  exact ⟨u, ul, step_expand g use eq.le ny late clear mx my⟩

#print axioms clear_diagonal
#print axioms step_expand
#print axioms force_growth

end Cerny156.Rigid
