/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Overlap149
public import Escape147

/-!
# One unavoidable mergeable set pays for every remaining rank loss
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


def Essential (δ : A → Q → Q) (S : Finset Q) : Prop :=
  ∀ w, ∃ x, run δ w x ∈ S

def Separates (δ : A → Q → Q) (S : Finset Q) (T : ℕ) : Prop :=
  ∀ ⦃x y : Q⦄, x ≠ y → ∃ u : List A, u.length ≤ T ∧ x ∈ inv δ S u ∧ y ∉ inv δ S u

theorem Separates.up (a : Separates δ S T) (t : T ≤ H) : Separates δ S H := by
  intro x y e
  obtain ⟨u,c,a,b⟩ := a e
  exact ⟨u,c.trans t,a,b⟩

theorem from_escape (sc : TransitiveAction δ) (ne : S.Nonempty)
    (col : collapse δ v S z) (small : Cerny147.SmallQuotients δ k) (hard : Hard δ X H)
    (len : Fintype.card Q - 1 + v.length ≤ B) (cost : (h+h)*B ≤ H)
    (many : Fintype.card Q < X.card + (X.card-k)*h)
    (time : (h+h)*B+2*Fintype.card Q ≤ T) :
    Separates δ S T := by
  intro x y e
  obtain ⟨w,c,d⟩ := Cerny147.escape small hard cost many e
  obtain ⟨u,l,r⟩ := cover sc ne (run δ w x)
  refine ⟨w++u,by rw [List.length_append]; omega,?_,?_⟩
  · rwa [Cerny149.mem_inv,run_cat,Function.comp_apply,← Cerny149.mem_inv]
  · intro j
    rw [Cerny149.mem_inv,run_cat,Function.comp_apply,← Cerny149.mem_inv] at j
    exact d ⟨u++v,by rw [List.length_append]; omega,
      (col.inv u _ r).trans (col.inv u _ j).symm⟩

theorem Essential.rank (all : Essential δ S) (sc : TransitiveAction δ)
    (ne : S.Nonempty) (col : collapse δ v S z) (w : List A) (r : ℕ)
    (possible : ∃ u, (out δ u).card ≤ r) :
    ∃ t, t.length ≤ ((out δ w).card - r)*(Fintype.card Q - 1 + v.length) ∧
      (out δ (w++t)).card ≤ r := by
  by_cases more : r < (out δ w).card
  · obtain ⟨u,c⟩ := possible
    have s : (out δ (u++w)).card < (out δ w).card := by
      rw [out, go_append]
      exact lt_of_le_of_lt (go_le δ _ _ ) (c.trans_lt more)
    obtain ⟨x,xw,nx⟩ := exists_mem_notMem_of_card_lt_card s
    obtain ⟨l,d,m⟩ := cover sc ne x
    obtain ⟨b,hit⟩ := all ((u++w)++l)
    rw [run_cat,Function.comp_apply,← Cerny149.mem_inv] at hit
    have sub : out δ (u++w) ⊆ out δ w := by
      rw [out, go_append]
      exact go_mono _ (subset_univ _) _
    have y : run δ (u++w) b ∈ out δ (u++w) := run_mem (mem_univ _) _ _
    have drop : (out δ (w++(l++v))).card < (out δ w).card := by
      rw [out,go_append]
      by_contra! e
      exact nx ((go_inj e xw (sub y) ((col.inv l _ m).trans
        (col.inv l _ hit).symm)).symm ▸ y)
    obtain ⟨t,c',g⟩ := Essential.rank all sc ne col (w++(l++v)) r ⟨u,c⟩
    refine ⟨(l++v)++t,?_,by simpa only [List.append_assoc] using g⟩
    have a := Nat.mul_le_mul_right (Fintype.card Q - 1 + v.length)
      (show (out δ (w++(l++v))).card - r + 1 ≤ (out δ w).card-r by omega)
    rw [Nat.add_mul,one_mul] at a
    simp only [List.length_append]
    omega
  · exact ⟨[],Nat.zero_le _,by simpa using le_of_not_gt more⟩
termination_by (out δ w).card

#print axioms Essential.rank
#print axioms from_escape

end Cerny151
