/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Space151

/-!
# A short test window controls each label a new prefix can delete
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


/-- An algebraic consequence of bounded omission and affordable saturation. -/
structure Window (δ : A → Q → Q) (S : Finset Q) (N T : ℕ) : Prop where
  loss : Loss δ 2
  sep : Separates δ S T
  deep : Fintype.card Q ≤ T
  missing : ∀ ⦃w : List A⦄, w.length ≤ N → ∀ (a : A) ⦃x⦄, x ∈ out δ w →
    x ∉ out δ (a::w) → ∃ p ∈ out δ w, ∃ y ∈ out δ w, ∃ z ∈ out δ w,
      Panel (Seen δ S T) x p y z

theorem window (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (sep : Separates δ S T) (b : Loss δ 2) (dt : Fintype.card Q ≤ T)
    (cost : Fintype.card Q - 1 + v.length ≤ B) (pos : 1 ≤ B)
    (need : Required δ S (N+3*B+T))
    (rig : Rigid δ S (N+3*B+T) (N+3*B+T+v.length)) :
    Window δ S N T := by
  have g := start sc ne col sep b dt cost need rig
  refine ⟨b,sep,dt,?_⟩
  intro w l a x m c
  have r : Ready δ B (N+3*B) 3 (out δ w) := ⟨w,by omega,rfl⟩
  have t : Ready δ B (N+3*B) 0 (out δ (a::w)) :=
    ⟨a::w,by rw [List.length_cons];omega,rfl⟩
  exact g.panel r m (fun h ↦ c (h.fixed g t (left_sub δ [a] w)))

theorem Window.omit (b : Window δ S N T) (m : x ∉ out δ [a]) :
    ∃ p y z, Panel (Seen δ S T) x p y z := by
  obtain ⟨p,_,y,_,z,_,e⟩ := b.missing (w:=[]) (Nat.zero_le _) a
    (by rw [out,go_nil]; exact mem_univ x) m
  exact ⟨p,y,z,e⟩

theorem Separates.ext (s : Separates δ S T)
    (e : ∀ f ∈ zone δ S, f x = f y) : x = y := by
  by_contra h
  obtain ⟨w,_,m,k⟩ := s h
  have := e _ (test_mem δ S w)
  simp [ones,m,k] at this

theorem Separates.vertex (s : Separates δ S T)
    (e : ∀ f ∈ zone δ S, f x + f x = f y + f z) : x = y ∧ x = z := by
  have h : x = y := by
    by_contra l
    obtain ⟨w,_,m,k⟩ := s l
    have j := e _ (test_mem δ S w)
    by_cases hz : z ∈ inv δ S w <;> norm_num [ones,m,k,hz] at j
  exact ⟨h,s.ext (fun f c ↦ by simpa [h] using e f c)⟩

theorem Rect.cancel (e : Rect δ S x p y z) (s : Separates δ S T)
    (h : x = y) : p = z :=
  s.ext (fun f c ↦ by simpa [h] using e f c)

theorem Rect.flip (e : Rect δ S x p y z) : Rect δ S y z x p :=
  fun f c ↦ (e f c).symm

theorem Rect.left (e : Rect δ S x p y z) : Rect δ S p x y z :=
  fun f c ↦ by rw [add_comm (f p) (f x),e f c]
theorem Rect.right (e : Rect δ S x p y z) : Rect δ S x p z y :=
  e.flip.left.flip

theorem Rect.same (e : Rect δ S x p y z) (s : Separates δ S T)
    (h : x = p) : x = y ∧ x = z := by
  subst p
  exact s.vertex e

#print axioms window

end Cerny151
