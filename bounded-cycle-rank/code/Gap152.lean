/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Mix152
public import Payment116

/-!
# Every long gap forces two simultaneous representatives of each fibre
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}

theorem contradict_price (sc : TransitiveAction δ) (loss : Cerny151.Loss δ d)
    (ps : 1 ≤ s) (big : entry d s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/s))
    (req : Required δ S ((Fintype.card Q)^2/s))
    (ne : S.Nonempty) (col : collapse δ v S z)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q)
    (dur : Fintype.card Q - 1 + v.length ≤ (Fintype.card Q)^2/s)
    (more : (out δ u).card < (out δ w).card) : False := by
  have e := scaled sc loss ps big size hard req ne col len
  obtain ⟨t,c,j⟩ := e.rank sc ne col w ((out δ w).card - 1) ⟨u,by omega⟩
  rw [show (out δ w).card - ((out δ w).card-1) = 1 by omega,one_mul] at c
  rw [out_append,hard_iff.mp hard t (c.trans dur)] at j
  omega

theorem gap_hard (P : Prices δ u p) (gap : p i + J < p (i+1))
    (paid : w.length = p i) (e : (out δ w).card + i = Fintype.card Q) :
    Hard δ (out δ w) J := by
  apply hard_iff.mpr
  intro v c
  refine (go_le ..).antisymm (le_of_not_gt ?_)
  intro m
  have h : p (i+1) ≤ p i + J := P.upgrade (v:=w++v) paid e (by rwa [out_append])
    (by rw [List.length_append];omega)
  omega

theorem gap_keeps (P : Prices δ u p) (gap : p i + J < p (i+1))
    (paid : w.length = p i) (e : (out δ w).card + i = Fintype.card Q)
    (h : v.length ≤ J) : out δ w ⊆ out δ (v++w) := by
  by_contra no
  have t := card_lt_card (show out δ (v++w) ⊂ out δ w from ⟨left_sub ..,no⟩)
  have l : p (i+1) ≤ p i + J := P.upgrade paid e t (by rw [List.length_append];omega)
  omega

theorem gap_meets (P : Prices δ u p) (gap : p i + J < p (i+1))
    (paid : w.length = p i) (e : (out δ w).card + i = Fintype.card Q)
    (h : v.length ≤ J) (xw : x ∈ out δ w) :
    ∃ y ∈ out δ v, run δ w y = x := by
  have z := gap_keeps P gap paid e h xw
  rw [out_append] at z
  exact mem_go.mp z

theorem gap_double (sc : TransitiveAction δ) (loss : Cerny151.Loss δ d)
    (ps : 1 ≤ s) (big : entry d s ≤ Fintype.card Q)
    (P : Prices δ u p) (gap : p i + J < p (i+1))
    (paid : w.length = p i) (e : (out δ w).card + i = Fintype.card Q)
    (more : (out δ u).card < (out δ w).card)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (time : v.length + (Fintype.card Q)^2/s ≤ J)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q)
    (dur : Fintype.card Q - 1 + v.length ≤ (Fintype.card Q)^2/s)
    (xw : x ∈ out δ w) :
    2 ≤ ((out δ v).filter (fun z ↦ run δ w z = x)).card := by
  obtain ⟨y,m,r⟩ := gap_meets P gap paid e (show v.length ≤ J by omega) xw
  by_contra! small
  have eq : ∀ z ∈ out δ v, run δ w z = x → z = y := by
    intro z a c
    exact (card_le_one.mp (show ((out δ v).filter (fun z ↦ run δ w z = x)).card ≤ 1 by
      omega)) z (mem_filter.mpr ⟨a,c⟩) y (mem_filter.mpr ⟨m,r⟩)
  have req : Required δ (pull δ v y) ((Fintype.card Q)^2/s) := by
    intro t l
    obtain ⟨z,o,k⟩ := gap_meets P gap paid e
      (show (t++v).length ≤ J by rw [List.length_append];omega) xw
    have j := eq z (left_sub δ t v o) k
    obtain ⟨q,rfl⟩ := in_range.mp o
    exact ⟨q,in_pull.mpr (by simpa only [run_cat,Function.comp_apply] using j)⟩
  obtain ⟨y',h⟩ := req [] (Nat.zero_le _)
  exact contradict_price sc loss ps big size
    ((gap_hard P gap paid e).down (by omega)) req ⟨y',h⟩ (fun _ h ↦ in_pull.mp h) len dur more

#print axioms gap_double

end Cerny152
