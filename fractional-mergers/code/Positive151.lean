/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Atomic151

/-!
# Every positive test survives each letter and hence every word
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


variable {z₀ : Q}

theorem Setup.impossible (s : Setup δ S v z₀ N T D) (safe : Locked δ S (D+v.length))
    (m : f ∈ zone δ S) (e : Away δ a f) (l : f x ≠ 0) (r : f y ≠ 0)
    (b : Panel (Seen δ S T) x p y z) : False := by
  obtain ⟨u,c,i,j⟩ := s.sep b.distinct.xz
  have d := s.tall
  have seen : Seen δ S D (inv δ S u) := ⟨u,c,rfl⟩
  have big : Seen δ S T (inv δ S u) := ⟨u,c.trans d,rfl⟩
  have g := ((b.cross big).mp (.inl i)).resolve_right j
  have away (t : Q) (h : f t ≠ 0) : t ∉ out δ [a] := fun k ↦ h (e _ k)
  have supp (t : Q) (h : f t ≠ 0) : t ∈ inv δ S u := by
    rcases s.win.loss.holes (away _ l) (away _ r) b.distinct.xy (away _ h) with rfl|rfl
    · exact i
    exact g
  obtain ⟨k,t⟩ := s.available (a::u) (by rw [List.length_cons]; omega)
  have j' : δ a k ∈ inv δ S u := Cerny149.mem_inv.mpr t
  exact l ((s.atomic safe m seen supp i j').trans (e _ (in_range.mpr ⟨k,rfl⟩)))

theorem Setup.positive (s : Setup δ S v z₀ N T D) (safe : Locked δ S (D+v.length))
    (m : f ∈ zone δ S) (e : Away δ a f) (nn : 0 ≤ f) : f = 0 := by
  funext x
  change f x = 0
  by_contra l
  obtain ⟨p,y,z,b⟩ := s.win.omit (a:=a) (x:=x) (fun k ↦ l (e _ k))
  have r : f y = 0 := by
    by_contra h
    exact s.impossible safe m e l h b
  have t : f z = 0 := by
    by_contra h
    exact s.impossible safe m e l h b.end_swap
  have a₁ : 0 ≤ f x := nn x
  have a₂ : 0 ≤ f p := nn p
  exact l (by linarith [b.rect s.win.deep f m])

theorem Setup.essential (s : Setup δ S v z₀ N T D) (lim : Fintype.card Q ^ 5 ≤ h^3)
    (nl : Fintype.card Q + h + (D+v.length) ≤ T) : Essential δ S := by
  have safe : Locked δ S (D+v.length) := fun _ _ _ _ _ k ↦ s.no_fold lim nl k
  intro w
  induction w with
  | nil => exact s.available [] (Nat.zero_le _)
  | cons a w ih =>
    obtain ⟨x,m⟩ := ih
    by_contra! l
    have away : Away δ a (ones (inv δ S w)) := by
      intro y i
      obtain ⟨z,rfl⟩ := in_range.mp i
      have t : δ a z ∉ inv δ S w := by rw [Cerny149.mem_inv]; exact l z
      simp [ones,t]
    have r := congrFun (s.positive safe (test_mem δ S w) away (ones_nonneg _)) x
    simp [ones,show x ∈ inv δ S w from Cerny149.mem_inv.mpr m] at r

#print axioms Setup.essential

end Cerny151
