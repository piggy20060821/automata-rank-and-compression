/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import SmallLaw150
public import Plateau150

/-!
# A common short-word distribution for all starting states
-/

@[expose] public section

noncomputable section

namespace Cerny150

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k j t H L B J K D T G N d s i r M U V : ℕ} {ε b : ℝ}
    {I : Type*} [Fintype I] {p : I → ℝ} {W : I → List A}

def freq (δ : A → Q → Q) (S : Finset Q) (W : I → List A) (p : I → ℝ) (x : Q) :=
  avg p fun i ↦ ones S (run δ (W i) x)

def EvenTest (δ : A → Q → Q) (S : Finset Q) (W : I → List A) (p : I → ℝ) (T : ℕ) :=
  ∀ x, ((T:ℝ)-1)*S.card ≤ Fintype.card Q * (T:ℝ) * freq δ S W p x ∧
    Fintype.card Q * (T:ℝ) * freq δ S W p x ≤ ((T:ℝ)+1)*S.card

/-- A separate probability law for each test. No joint law for
different S, inverse letters or free permutations are required. -/
def HasLaw (δ : A → Q → Q) (S : Finset Q) (T D : ℕ) :=
  ∃ (I : Type uQ) (_ : Fintype I) (W : I → List A) (p : I → ℝ),
    Fintype.card I ≤ Fintype.card Q + 1 ∧ Law p ∧ (∀ i, (W i).length ≤ D) ∧
    EvenTest δ S W p T

theorem HasLaw.make {I : Type uQ} [Fintype I] (W : I → List A) (p : I → ℝ)
    (hp : Law p) (cost : ∀ i, (W i).length ≤ D)
    (h : EvenTest δ S W p T) : HasLaw δ S T D := by
  obtain ⟨U,inst,e,q,n,l,r⟩ := small_law hp (fun i x ↦ ones S (run δ (W i) x))
  refine ⟨U,inst,fun j ↦ W (e j),q,n,l,fun j ↦ cost _,fun x ↦ ?_⟩
  have e' : freq δ S (fun j ↦ W (e j)) q x = freq δ S W p x := r x
  rw [e']
  exact h x

theorem HasLaw.mono (h : HasLaw δ S T D) (l : D ≤ B) : HasLaw δ S T B := by
  obtain ⟨U,inst,e,q,n,m,r,z⟩ := h
  exact ⟨U,inst,e,q,n,m,fun i ↦ (r i).trans l,z⟩

private theorem pick (δ : A → Q → Q) (S : Finset Q) (j : ℕ) :
    ∃ W : ↥(orbit δ S j) → List A, (∀ i, (W i).length ≤ j) ∧
      ∀ x, (∑ i, ones S (run δ (W i) x)) = (degree δ S j x:ℝ) := by
  have h (i : ↥(orbit δ S j)) : ∃ w, w.length ≤ j ∧ inv δ S w = i.val := by
    obtain ⟨w,l,_,e⟩ := mem_orbit.mp i.property
    exact ⟨w,l,e⟩
  choose W l e using h
  refine ⟨W,l,fun x ↦ ?_⟩
  have b (i : ↥(orbit δ S j)) : ones S (run δ (W i) x) = if x ∈ i.val then 1 else 0 := by
    simp only [ones,← Cerny149.mem_inv,e]
  simp_rw [b]
  rw [← sum_subtype (orbit δ S j) (fun _ ↦ Iff.rfl) (fun P ↦ if x ∈ P then (1:ℝ) else 0)]
  simp [sum_boole,degree]

theorem ST.balance (st : ST δ) (S : Finset Q) (sz : 0 < S.card)
    (t : 0 < T) (sm : Fintype.card Q < 2^d) :
    HasLaw δ S T (Fintype.card Q*T*(d*S.card)) := by
  obtain ⟨j,lj,h⟩ := near_degrees st S sz t sm
  obtain ⟨W,l,e⟩ := pick δ S j
  let m := (orbit δ S j).card
  let p (_i : ↥(orbit δ S j)) := (m:ℝ)⁻¹
  have nm : 0 < m := card_pos.mpr (orbit_nonempty ..)
  have pm : 0 < (m:ℝ) := by exact_mod_cast nm
  have law : Law p := by
    refine ⟨fun _ ↦ inv_nonneg.mpr pm.le,?_⟩
    simp only [p,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_inv_cancel₀ pm.ne'
  refine HasLaw.make W p law (fun i ↦ (l i).trans lj.le) (fun x ↦ ?_)
  have mul : (m:ℝ) * freq δ S W p x = degree δ S j x := by
    simp only [freq,avg,p,← mul_sum,e]
    rw [← mul_assoc,mul_inv_cancel₀ pm.ne',one_mul]
  obtain ⟨a,b⟩ := h x
  have a' : (T:ℝ) * (m * (S.card:ℝ)) ≤ Fintype.card Q * (T:ℝ) * degree δ S j x +
      m*(S.card:ℝ) := by exact_mod_cast a
  have b' : Fintype.card Q * (T:ℝ) * degree δ S j x ≤ (T:ℝ) * (m * (S.card:ℝ)) +
      m*(S.card:ℝ) := by exact_mod_cast b
  rw [← mul] at a' b'
  constructor <;> apply le_of_mul_le_mul_left _ pm <;> linarith only [a',b']

#print axioms ST.balance

end Cerny150
