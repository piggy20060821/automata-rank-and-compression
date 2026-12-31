/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Positive151
public import Whole149

/-!
# A pinned short word pays the rest of the rank reduction
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r : ℕ} {b ε : ℝ}


theorem from_pin (sc : TransitiveAction δ) (two : Loss δ 2)
    (small : Cerny147.SmallQuotients δ K) (hard : Hard δ X H)
    (mix : Spread δ (ones univ - b • ones X) M ε) (hb : 0 ≤ b) (wide : b+ε < (k:ℝ)) (pk : 1 ≤ k)
    (pin : Cerny116.Pinned δ v z J)
    (len : Fintype.card Q - 1 + v.length ≤ B) (pos : 1 ≤ B)
    (many : Fintype.card Q < X.card + (X.card-K)*r)
    (cost : (r+r)*B ≤ H) (elapsed : (r+r)*B+2*Fintype.card Q ≤ D)
    (enough : Fintype.card Q^5 ≤ h^3)
    (tall : Fintype.card Q + h + (D+v.length) ≤ T)
    (fix : D+v.length ≤ N) (sum : N+3*B+T ≤ U)
    (price : M + k*(U+v.length+Fintype.card Q) ≤ J) (safe : J ≤ H)
    (target : List A) :
    ∃ w : List A, w.length ≤ Fintype.card Q*B ∧
      (out δ w).card ≤ (out δ target).card := by
  have req : Required δ (pull δ v z) J := by
    intro w t
    obtain ⟨x,_,e⟩ := mem_go.mp (pin w t)
    exact ⟨x,in_pull.mpr (by simpa only [run_cat,Function.comp_apply] using e)⟩
  obtain ⟨i,hi⟩ := req [] (Nat.zero_le _)
  have ne : (pull δ v z).Nonempty := ⟨i,hi⟩
  have col : collapse δ v (pull δ v z) z := fun _ g ↦ in_pull.mp g
  have sep := from_escape sc ne col small hard len cost many elapsed
  have edge : U ≤ U+v.length+Fintype.card Q := by omega
  have max : U ≤ k*(U+v.length+Fintype.card Q) :=
    edge.trans (Nat.le_mul_of_pos_left _ pk)
  have hi₁ := Nat.mul_le_mul_left k
    (show U+v.length+(Fintype.card Q-1) ≤ U+v.length+Fintype.card Q by omega)
  have hi₂ : (k-1)*(U+v.length+(Fintype.card Q-1)) + U ≤ k*(U+v.length+Fintype.card Q) := by
    have hs := Nat.mul_le_mul_left (k-1)
      (show U+v.length+(Fintype.card Q-1) ≤ U+v.length+Fintype.card Q by omega)
    conv_rhs => lhs; rw [← Nat.sub_add_cancel pk]
    rw [Nat.add_mul, one_mul]
    omega
  have rig : Rigid δ (pull δ v z) U (U+v.length) :=
    rigid sc mix hb hard req wide (by omega) (by omega)
  have low : Fintype.card Q ≤ D := by omega
  have win := window (N:=N) sc ne col (sep.up (show D ≤ T by omega)) two (by omega)
    len pos (fun u l ↦ req u (by omega))
      (fun _ l _ c ↦ rig (l.trans sum) (by omega))
  have ass : Setup δ (pull δ v z) v z N T D :=
    ⟨sc,win,sep,col,fun u l ↦ req u (by omega),
      fun _ l _ c ↦ rig (by omega) (by omega),low,fix,by omega⟩
  obtain ⟨w,c,d⟩ := (ass.essential enough tall).rank sc ne col [] _
    (show ∃ u, (out δ u).card ≤ (out δ target).card from ⟨target,le_rfl⟩)
  exact ⟨w,c.trans (Nat.mul_le_mul ((Nat.sub_le ..).trans (card_le_univ _)) len),
    by simpa using d⟩

#print axioms from_pin

end Cerny151
