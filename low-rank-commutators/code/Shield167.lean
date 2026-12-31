/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Guard167
public import RedirectThin156

/-!
# Paying a small exceptional set at each return to a sparse image
-/

@[expose] public section

noncomputable section

namespace Cerny167

open Finset Cerny104 Cerny105
open scoped Classical

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E R : Finset Q} {x y z : Q} {u v w p : List A}
    {n m k h d H L B J K D T N M j s i c e g a t l r q U : ℕ}
open Cerny155.Redirect Cerny156.Redirect Cerny156.Variable

/-- T is the terminal protection, L the amount paid on each block of price up to B.
The sparse set D includes the diagonal. -/
structure Shield (δ : A → Q → Q) (p : List A) (B T L j K : ℕ) : Prop where
  room : B ≤ T
  proof : ∃ (D : Finset (Q × Q)) (U d q g r : ℕ),
    0 < d ∧ Fintype.card Q ≤ q*d ∧ 2*r ≤ j ∧
    Fintype.card Q*q+g ≤ L ∧ (B+1)*q ≤ r*g ∧
    T+K*L+B ≤ U ∧
    (∀ x ∈ out δ p, ∀ y ∈ out δ p, ¬ Apart δ U x y → (x,y) ∈ D) ∧
    (D.card : ℝ) < Cerny156.Crossing.gain d * (Fintype.card Q : ℝ)^2

theorem Shield.step (h : Shield δ p B T L j K) (start : X ⊆ out δ p)
    (fr : Free δ (t+L) X) (lo : T ≤ t) (hi : t+L ≤ T+K*L) (cost : w.length ≤ B) :
    ∃ Y ⊆ go δ X w, Free δ t Y ∧ X.card ≤ Y.card + j := by
  obtain ⟨D,U,d,q,g,r,dp,nq,s,lg,bg,a,low,small⟩ := h.proof
  have len := cost.trans (h.room.trans (lo.trans (Nat.le_add_right t L)))
  by_contra nope
  apply sparse_loss (u:=w) (j:=j) (r:=r) (l:=t) (g:=g) dp nq fr len
    (fun _ x _ y ↦ low _ (start x) _ (start y)) small (by omega) _ s (by omega)
    ((Nat.mul_le_mul_right q (Nat.succ_le_succ cost)).trans bg)
  intro Z sz fz
  have cmp : X.card > (go δ Z w).card + j := by
    by_contra! good
    exact nope ⟨go δ Z w,go_mono δ sz w,fz,good⟩
  have eq : (go δ Z w).card = Z.card :=
    card_image_of_injOn ((fr.subset sz).injects len)
  omega

/-- The bound is uniform in the inputs between repetitions, with no assumption
that they preserve all of the current labels. -/
theorem Shield.many (h : Shield δ p B T L j K) (start : X ⊆ out δ p)
    (a : Guard p B k w) (le : k ≤ K) (fr : Free δ (T+K*L) X) :
    ∃ Y ⊆ go δ X w, Y ⊆ out δ p ∧ Free δ (T+(K-k)*L) Y ∧ X.card ≤ Y.card+k*j := by
  induction a with
  | nil =>
    simp only [go_nil,Nat.sub_zero,Nat.zero_mul,Nat.add_zero]
    exact ⟨X,Subset.rfl,start,fr,le_rfl⟩
  | @step i v z old s ih =>
    obtain ⟨Z,sub,root,protect,size⟩ := ih (by omega)
    rw [show K-i = K-(i+1)+1 by omega,Nat.succ_mul,← Nat.add_assoc] at protect
    have t := Nat.mul_le_mul_right L (show K-(i+1)+1 ≤ K by omega)
    rw [Nat.succ_mul] at t
    obtain ⟨Y,r,f,c⟩ := h.step root protect (Nat.le_add_right ..) (by omega) s
    rw [go_append,Nat.succ_mul]
    refine ⟨Y,r.trans (go_mono δ sub _),r.trans ?_,f,by omega⟩
    rw [go_append]
    exact go_sub ..

omit [Fintype Q] in
theorem send_free (fr : Free δ t X) (b : l + p.length ≤ t) : Free δ l (go δ X p) := by
  intro x hx y hy n w c
  obtain ⟨x,hx₀,rfl⟩ := mem_go.mp hx
  obtain ⟨y,hy₀,rfl⟩ := mem_go.mp hy
  have ne : x ≠ y := fun e ↦ n (congrArg _ e)
  simpa only [run_cat,Function.comp_apply] using
    fr _ hx₀ _ hy₀ ne (p++w) (by rw [List.length_append]; omega)

theorem Shield.enter (h : Shield δ p B T L j K) (b : p.length ≤ B)
    (a : Guard p B k w) (le : k ≤ K) (fr : Free δ (T+K*L+B) X) :
    ∃ Y ⊆ go δ X (p++w), Free δ T Y ∧ X.card ≤ Y.card+K*j := by
  obtain ⟨Y,s,_,f,g⟩ := h.many (go_sub δ X p) a le (send_free fr (by omega))
  rw [go_append]
  have eq : (go δ X p).card = X.card := card_image_of_injOn (fr.injects (by omega))
  refine ⟨Y,s,f.down (by omega),?_⟩
  rw [eq] at g
  exact g.trans (Nat.add_le_add_left (Nat.mul_le_mul_right j le) _)

#print axioms Shield.enter

end Cerny167
