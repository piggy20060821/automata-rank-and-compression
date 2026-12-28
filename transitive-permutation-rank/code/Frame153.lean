/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Terminal153
public import Theorem152
public import Roots153

/-!
# Getting bounded loss at every first physical choice
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny152

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}


def Mild (δ : A → Q → Q) (B K : ℕ) (w : List A) :=
  ∀ u : List A, u.length ≤ B → (out δ w \ out δ (u++w)).card ≤ K

/-- Either the current image suffices or one more prepend loses many points. -/
theorem find_frame (w : List A) (B : ℕ) (h : (out δ w).card ≤ m*K) :
    ∃ v, v.length ≤ w.length + m*B ∧ Mild δ B K v := by
  induction m generalizing w with
  | zero =>
    rw [Nat.zero_mul] at h
    exact ⟨w,Nat.le_add_right ..,fun _ _ ↦
      (card_le_card sdiff_subset).trans (h.trans (Nat.zero_le _))⟩
  | succ m ih =>
    by_cases b : Mild δ B K w
    · exact ⟨w,Nat.le_add_right ..,b⟩
    unfold Mild at b
    push Not at b
    obtain ⟨u,i,c⟩ := b
    rw [card_sdiff_of_subset (left_sub ..)] at c
    rw [Nat.succ_mul] at h
    obtain ⟨v,l,d⟩ := ih (u++w) (by omega)
    rw [List.length_append] at l
    rw [Nat.succ_mul]
    exact ⟨v,by omega,d⟩

theorem initial_frame (δ : A → Q → Q) (B : ℕ) (m : Fintype.card Q ≤ t*K) :
    ∃ v : List A, v.length ≤ t*B ∧ Mild δ B K v := by
  simpa using find_frame (δ:=δ) [] (K:=K) (m:=t) B ((card_le_univ _).trans m)

theorem response (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (b : Fintype.card Q - 1 + v.length ≤ B)
    (maxi : MaximalWithin δ S V)
    (price : w.length + (k+2)*B ≤ D)
    (time : D+H+v.length ≤ V)
    (mild : Mild δ B K w) (m : x ∈ out δ w) :
    ∃ Y, Ready δ B D (k+1) Y ∧ Y ⊆ out δ w ∧ x ∈ Y ∧ (out δ w \ Y).card ≤ K ∧
      (∀ ⦃C⦄, Seen δ S H C → x ∈ C → ∀ y ∈ Y, y ∈ C → y = x) ∧
      ∃ u, Y = out δ u ∧ ∀ y, run δ u y = x → y ∈ S := by
  obtain ⟨p,rfl⟩ := in_range.mp m
  obtain ⟨u,l,e⟩ := sc.short z p
  have cost : (v++u).length ≤ B := by rw [List.length_append]; omega
  let a := (v++u)++w
  have bill : a.length+(k+1)*B ≤ D := by
    rw [show k+2 = (k+1)+1 from rfl,Nat.succ_mul (k+1)] at price
    rw [show a.length = (v++u).length+w.length from List.length_append]
    omega
  have c : collapse δ a S (run δ w p) := by
    intro y t
    simp only [a,run_cat,Function.comp_apply,col y t,e]
  obtain ⟨y,j⟩ := ne
  refine ⟨out δ a,⟨a,bill,rfl⟩,left_sub ..,in_range.mpr ⟨y,c y j⟩,
    mild _ cost,?_,a,rfl,?_⟩
  · rintro _ ⟨t,h,rfl⟩ i x o q
    obtain ⟨r,rfl⟩ := in_range.mp o
    have m : r ∈ S := by
      apply maxi (w:=a++(t++v)) (by simp only [List.length_append]; omega)
      intro y j
      rw [run_cat,Function.comp_apply,Function.comp_apply,c y j]
      exact (col.inv t _ i).trans (col.inv t _ q).symm
    exact c _ m
  intro r e
  exact maxi (w:=a) (by omega) (fun y j ↦ (c y j).trans e.symm)

#print axioms response


theorem prepare (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (b : Fintype.card Q - 1 + v.length ≤ B)
    (req : Required δ S J) (maxi : MaximalWithin δ S J)
    (lh : Fintype.card Q - 1 ≤ H)
    (many : Fintype.card Q ≤ q*K) (price : (q+(k+2))*B ≤ D)
    (time : D+H+v.length ≤ J) :
    ∃ R Z, R.Nonempty ∧ Starts (Seen δ S H) (Ready δ B D) R Z k (K+1) ∧
      ∀ x ∈ R, ∃ u, Z x = out δ u ∧ ∀ y, run δ u y = x → y ∈ S := by
  obtain ⟨w,i,d⟩ := initial_frame δ B many
  rw [Nat.add_mul] at price
  have paid : w.length + (k+2)*B ≤ D := by omega
  have one := fun x m ↦ response sc ne col b maxi paid time d (x:=x) m
  choose! Z a u e c f r using one
  refine ⟨out δ w,Z,⟨_,in_range.mpr ⟨ne.choose,rfl⟩⟩,?_,r⟩
  refine ⟨play sc ne col req maxi.rigid lh b (by omega) time,?_,a,u,e,f⟩
  intro x h
  exact (card_insert_le ..).trans (Nat.add_le_add_right (c x h) _)

#print axioms prepare

end Cerny153
