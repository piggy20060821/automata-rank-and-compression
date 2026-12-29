/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Far113
public import Third113

/-!
# Short images covering all states with a uniform loss allowance under left extensions
-/

@[expose] public section

noncomputable section

namespace Cerny113

open Finset Cerny104 Cerny105

variable {Q A : Type*} [DecidableEq Q]
    {δ : A → Q → Q} {q i j k : ℕ} {D B C : Finset (Finset Q)}
    {E F H G X Y : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {f : Q → Q}

variable {t h b l s m R e j' : ℕ}

variable {p : Q} {P S : Finset Q} {n r : ℕ} [Fintype Q]

open Cerny110 Cerny111 Cerny112

variable {g : Q → Q} {I : Q → Finset Q} {F' : Q → List A} {L W H' : ℕ}

/-- Take a minimum-rank word and reselect after another two whole
single-state diameters. A total loss n is impossible. -/
theorem level (δ : A → Q → Q) (sz : 2 ≤ Fintype.card Q) (enough : Fintype.card Q ≤ j*(e+1)) :
    ∃ w : List A, w.length + 2*Fintype.card Q ≤ 2*j*Fintype.card Q ∧
      ∀ v : List A, v.length ≤ w.length + 2*Fintype.card Q →
        (out δ w).card ≤ (out δ v).card + e := by
  by_contra! bad
  have more (i : ℕ) (le : i ≤ j) : ∃ w : List A, w.length ≤ 2*i*Fintype.card Q ∧
      (out δ w).card + i*(e+1) ≤ Fintype.card Q := by
    induction i with
    | zero => exact ⟨[],by simp,by simp [out]⟩
    | succ i ih =>
      obtain ⟨u,d,h⟩ := ih (by omega)
      have l := Nat.mul_le_mul_right (Fintype.card Q)
        (Nat.mul_le_mul_left 2 le)
      have eq : 2*(i+1)*Fintype.card Q = 2*i*Fintype.card Q + 2*Fintype.card Q := by ring
      obtain ⟨v,f,t⟩ := bad u (by omega)
      exact ⟨v,by omega,by rw [Nat.succ_mul];omega⟩
  obtain ⟨w,_,d⟩ := more j le_rfl
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  have b := free_count δ x w
  omega

theorem spread (sc : TransitiveAction δ) (p : Q) (w : List A) :
    ∃ F' : Q → List A, (∀ x, x ∈ out δ (F' x)) ∧
      (∀ x, (F' x).length ≤ w.length + (Fintype.card Q-1)) ∧
      ∀ x, (out δ (F' x)).card ≤ (out δ w).card := by
  choose a d f using sc.short (run δ w p)
  refine ⟨fun x ↦ w++a x,?_,?_,?_⟩
  · intro x
    exact mem_go.mpr ⟨p,mem_univ _,by rw [run_cat]; exact f x⟩
  · intro x
    rw [List.length_append]
    exact Nat.add_le_add_left (d _) _
  intro x
  rw [out_append]
  exact go_le ..

theorem horizon_volume (safe : Alone δ p h) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) :
    Fintype.card Q + 2*h ≤ volume δ h := by
  cases h with
  | zero =>
    have l : (∑ _ : Q, 1) ≤ volume δ 0 :=
      sum_le_sum fun _ m ↦ card_pos.mpr ⟨_,self_near m ..⟩
    simpa using l
  | succ h =>
    obtain ⟨y,n,w,_,e⟩ := basic_catch sz p small
    have b : Beyond δ h := by
      refine ⟨p,y,⟨w,e⟩,?_⟩
      rintro ⟨u,d,c⟩
      exact n (safe u (by omega) (mem_singleton_self _) c).symm
    exact b.size

theorem plate_budget (sc : TransitiveAction δ) (sz : 2 ≤ Fintype.card Q)
    (small : (out δ v).card ≤ 1) (k : ℕ)
    (safe : Alone δ p (w.length+2*Fintype.card Q+h))
    (test : ∀ u : List A, u.length ≤ w.length + 2*Fintype.card Q →
        (out δ w).card ≤ (out δ u).card + e) :
    ∃ (F' : Q → List A) (g : Q → Q),
      (∀ i, piece g i ⊆ out δ (F' i)) ∧
      (∀ i, (out δ (F' i)).card ≤ (out δ w).card) ∧
      (∀ i, (F' i).length ≤ w.length + (Fintype.card Q-1)) ∧
      2*reserve g k (out δ w).card (out δ w).card + 2*h ≤
        Fintype.card Q * Fintype.card Q + 2*(e+k)*Fintype.card Q := by
  obtain ⟨f,cover,short,sm⟩ := spread sc p w
  obtain ⟨g,G,ord⟩ := ordered (I:=fun x ↦ out δ (f x)) cover
  refine ⟨f,g,G,sm,short,far_budget G ord ?_ sm
    (horizon_volume (p:=p) (safe.lower (by omega)) sz small) k⟩
  intro i x hx
  have l := short i
  refine retire_far sc (p:=p) (safe.lower (by omega)) ?_ hx
  intro u d
  exact test _ (by rw [List.length_append];omega)

#print axioms plate_budget

end Cerny113

