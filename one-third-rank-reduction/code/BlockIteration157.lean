/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import BlockAdd157

/-!
# Repeated additions within one fixed conflict relation
-/

@[expose] public section

noncomputable section

namespace Cerny157.Block

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny149 Cerny151 Cerny154 Cerny156.Rigid
open scoped Classical

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {𝒞 : Finset Q → Prop} {W F X Y I J P R : Finset Q} {a b x y z : Q}
    {u p v q w : List A} {h H L T M t k j : ℕ}

theorem Pack.step (win : Window δ 𝒞 h L) (hh : h ≤ H) (hit : Required δ F (H+L))
    (pack : Pack δ H L T w X) (two : F ∩ out δ q = {a,b})
    (avoid : ∃ s : List A, Disjoint F (out δ (s ++ q)))
    (coal : ∀ x ∈ F, ∀ y ∈ F, run δ p x = run δ p y)
    (kq : Fintype.card Q - 1 + q.length ≤ k) (room : w.length + k + p.length ≤ T)
    (clear : ∀ z, ¬ Mutual δ H L T z z) :
    ∃ (u : List A) (Y : Finset Q), u.length ≤ k ∧ Y.card = X.card + 1 ∧
      Pack δ H L T (w ++ u) Y := by
  obtain ⟨u,l,d⟩ := miss_block (X:=X) avoid coal (fun _ ix _ iy ne v vl ↦
    pack.keeps win hh (by omega) ix iy ne)
  have ap := pack.after (u ++ q)
  rw [← List.append_assoc] at ap
  have h₀ : (w ++ u ++ q).length ≤ T := by simp only [List.length_append]; omega
  have m (r : List A) := candidate_hit (p:=r) hit h₀ two.le
  have miss (x : Q) (ix : x ∈ ({a,b} : Finset Q)) : x ∉ go δ X (u ++ q) := by
    rw [← two] at ix
    exact disjoint_left.mp d (mem_inter.mp ix).1
  obtain ⟨Y,size,more⟩ := ap.expand clear m (miss a (by simp)) (miss b (by simp))
  rw [pack.same win hh (by rw [List.length_append]; omega)] at size
  rw [List.append_assoc] at more
  exact ⟨u ++ q,Y,by rw [List.length_append]; omega,size,more⟩

/-- The cost is the length of the accumulated word plus the length of
a single merger test. No price is subtracted per binary elimination. -/
theorem Pack.repeat (win : Window δ 𝒞 h L) (hh : h ≤ H) (hit : Required δ F (H+L))
    (pack : Pack δ H L T w X) (two : F ∩ out δ q = {a,b})
    (avoid : ∃ s : List A, Disjoint F (out δ (s ++ q)))
    (coal : ∀ x ∈ F, ∀ y ∈ F, run δ p x = run δ p y)
    (kq : Fintype.card Q - 1 + q.length ≤ k) (room : w.length + j*k + p.length ≤ T)
    (clear : ∀ z, ¬ Mutual δ H L T z z) :
    ∃ (u : List A) (Y : Finset Q), u.length ≤ j*k ∧ Y.card = X.card + j ∧
      Pack δ H L T (w ++ u) Y := by
  induction j with
  | zero => exact ⟨[],X,by simp,by simp,by simpa⟩
  | succ j ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨u,Y,l,yc,bk⟩ := ih (by omega)
    obtain ⟨v,Z,m,zc,fin⟩ := bk.step win hh hit two avoid coal kq
      (by rw [List.length_append]; omega) clear
    rw [List.append_assoc] at fin
    exact ⟨u ++ v,Z,by rw [List.length_append]; omega,by omega,fin⟩

#print axioms Pack.step
#print axioms Pack.repeat

end Cerny157.Block
