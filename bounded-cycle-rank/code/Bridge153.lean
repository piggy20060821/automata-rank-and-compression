/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Forever153
public import Gap152

/-!
# Double representation at every macroscopic price gap
-/

@[expose] public section

noncomputable section

namespace Cerny153

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151 Cerny110 Cerny114 Cerny116

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}
    {p : ℕ → ℕ} {i : ℕ}
    {Z : Q → Finset Q} {ℋ : Finset Q → Prop} {Dct : Finset (Finset Q)}
    {g : Q → Q} {w₀ : List A} {a₀ b₀ e l c : ℕ}
    {Exc : (Q → Q) → Finset Q} {A₀ : Finset ℕ}

def limitN (s : ℕ) := max (boost s s) (cutoff (boost s s))

theorem scaled (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : limitN s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (req : Required δ S ((Fintype.card Q)^2/s))
    (ne : S.Nonempty) (col : collapse δ v S z)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q) :
    Essential δ S := by
  obtain ⟨h,b⟩ := max_le_iff.mp big
  have t := boost_up ps ps
  refine forever sc ne col (ps.trans t) b len ?_ (Cerny152.max_scaled sc ps size hard req h)
  intro w l
  apply req
  rw [sq]
  exact l.trans (Nat.div_le_div_left t ps)

theorem fixed_label (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : limitN s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (h : ∀ w : List A, w.length ≤ (Fintype.card Q)^2/s → x ∈ out δ w) :
    ∀ w : List A, x ∈ out δ w := by
  have req : Required δ {x} ((Fintype.card Q)^2/s) := by
    intro w l
    obtain ⟨y,e⟩ := in_range.mp (h w l)
    exact ⟨y,mem_singleton.mpr e⟩
  have t : 1 ≤ boost s s := ps.trans (boost_up ps ps)
  have len : Fintype.card Q - 1 + ([] : List A).length ≤ boost s s * Fintype.card Q :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ t)
  have col : collapse δ [] {x} x := fun _ g ↦ mem_singleton.mp g
  intro w
  obtain ⟨z,l⟩ := scaled sc ps big size hard req (singleton_nonempty _) col len w
  exact in_range.mpr ⟨z,mem_singleton.mp l⟩

#print axioms scaled
#print axioms fixed_label

theorem contradict_price (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : limitN s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (hard : Hard δ (out δ w) ((Fintype.card Q)^2/s))
    (req : Required δ S ((Fintype.card Q)^2/s))
    (ne : S.Nonempty) (col : collapse δ v S z)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q)
    (dur : Fintype.card Q - 1 + v.length ≤ (Fintype.card Q)^2/s)
    (more : (out δ u).card < (out δ w).card) : False := by
  have e := scaled sc ps big size hard req ne col len
  obtain ⟨t,c,j⟩ := e.rank sc ne col w ((out δ w).card - 1) ⟨u,by omega⟩
  rw [show (out δ w).card - ((out δ w).card-1) = 1 by omega,one_mul] at c
  rw [out_append,hard_iff.mp hard t (c.trans dur)] at j
  omega

theorem gap_double (sc : TransitiveAction δ)
    (ps : 1 ≤ s) (big : limitN s ≤ Fintype.card Q)
    (P : Prices δ u p) (gap : p i + J < p (i+1))
    (paid : w.length = p i) (e : (out δ w).card + i = Fintype.card Q)
    (more : (out δ u).card < (out δ w).card)
    (size : Fintype.card Q ≤ s*(out δ w).card)
    (time : v.length + (Fintype.card Q)^2/s ≤ J)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q)
    (dur : Fintype.card Q - 1 + v.length ≤ (Fintype.card Q)^2/s)
    (xw : x ∈ out δ w) :
    2 ≤ ((out δ v).filter (fun z ↦ run δ w z = x)).card := by
  obtain ⟨y,m,r⟩ := Cerny152.gap_meets P gap paid e (show v.length ≤ J by omega) xw
  by_contra! small
  have eq : ∀ z ∈ out δ v, run δ w z = x → z = y := by
    intro z a c
    exact (card_le_one.mp (show ((out δ v).filter (fun z ↦ run δ w z = x)).card ≤ 1 by
      omega)) z (mem_filter.mpr ⟨a,c⟩) y (mem_filter.mpr ⟨m,r⟩)
  have req : Required δ (pull δ v y) ((Fintype.card Q)^2/s) := by
    intro t l
    obtain ⟨z,o,k⟩ := Cerny152.gap_meets P gap paid e
      (show (t++v).length ≤ J by rw [List.length_append];omega) xw
    have j := eq z (left_sub δ t v o) k
    obtain ⟨q,rfl⟩ := in_range.mp o
    exact ⟨q,in_pull.mpr (by simpa only [run_cat,Function.comp_apply] using j)⟩
  obtain ⟨y',h⟩ := req [] (Nat.zero_le _)
  exact contradict_price sc ps big size
    ((Cerny152.gap_hard P gap paid e).down (by omega)) req ⟨y',h⟩ (fun _ h ↦ in_pull.mp h) len dur more

#print axioms gap_double

end Cerny153
