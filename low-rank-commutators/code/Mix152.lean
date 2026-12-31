/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Theorem152
public import Rates149

/-!
# Large resistant sets supply maximality at a smaller scale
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

def entry (d s : ℕ) := max (boost s s) (Cerny152.threshold d (boost s s))

theorem max_scaled (sc : TransitiveAction δ) (ps : 1 ≤ s)
    (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (req : Required δ S ((Fintype.card Q)^2/s))
    (big : boost s s ≤ Fintype.card Q) :
    MaximalWithin δ S (Fintype.card Q*Fintype.card Q/boost s s) := by
  let n := Fintype.card Q
  let k := Cerny149.width s s
  have wide : ((s*(8*s+1):ℕ):ℝ)+8*s < (k:ℝ) := by
    unfold k Cerny149.width
    push_cast
    linarith
  have rate := rates ps ps big
  intro w l x h
  let : Nonempty Q := ⟨x⟩
  have c : w.length ≤ n^2/boost s s := by rw [sq];exact l
  have p : n/(4*s)*(n-1) + k*(w.length+(n-1)) ≤ n^2/s := by
    apply le_trans _ (le_trans (Nat.le_add_right ..) rate)
    exact Nat.add_le_add_left (Nat.mul_le_mul (show k ≤ 9*k by omega) (by unfold n at *;omega)) _
  have v := Nat.mul_le_mul_right (w.length+(n-1)) (Nat.sub_le k 1)
  exact maximal sc (at_scale sc ps ps size) (by positivity) hard req wide
    ((Nat.add_le_add_left v _).trans p) p h

theorem scaled (sc : TransitiveAction δ) (loss : Cerny151.Loss δ d)
    (ps : 1 ≤ s) (big : entry d s ≤ Fintype.card Q)
    (size : Fintype.card Q ≤ s*X.card)
    (hard : Hard δ X ((Fintype.card Q)^2/s))
    (req : Required δ S ((Fintype.card Q)^2/s))
    (ne : S.Nonempty) (col : collapse δ v S z)
    (len : Fintype.card Q - 1 + v.length ≤ boost s s * Fintype.card Q) :
    Essential δ S := by
  obtain ⟨h,b⟩ := max_le_iff.mp big
  have t := boost_up ps ps
  refine bounded sc ne col loss (ps.trans t) b len ?_ (max_scaled sc ps size hard req h)
  intro w l
  apply req
  rw [sq]
  exact l.trans (Nat.div_le_div_left t ps)

theorem fixed_label (sc : TransitiveAction δ) (loss : Cerny151.Loss δ d)
    (ps : 1 ≤ s) (big : entry d s ≤ Fintype.card Q)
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
  obtain ⟨z,l⟩ := scaled sc loss ps big size hard req (singleton_nonempty _) col len w
  exact in_range.mpr ⟨z,mem_singleton.mp l⟩

#print axioms scaled
#print axioms fixed_label

end Cerny152
