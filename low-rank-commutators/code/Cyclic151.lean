/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Return151

/-!
# Moving a cheap merger past one step of a cyclic square
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


open Function
variable {z₀ : Q}

omit [Fintype Q] [DecidableEq Q] in
theorem via_repeat (m : MeetBy δ B ((δ a)^[k] x) ((δ a)^[k] p))
    (c : k+B ≤ L) : MeetBy δ L x p := by
  apply MeetBy.before (w:=List.replicate k a) (t:=B)
  · simpa only [jump] using m
  simpa only [List.length_replicate] using c

omit [Fintype Q] [DecidableEq Q] in
theorem back_one (m : MeetBy δ B x p) (start : 0 < k)
    (r : (δ a)^[k] x = x) (s : (δ a)^[k] p = p)
    (time : k+B ≤ L) : MeetBy δ L (δ a x) (δ a p) := by
  cases k with
  | zero => omega
  | succ k =>
    apply via_repeat (a:=a) (k:=k) (B:=B) _ (by omega)
    rwa [← iterate_succ_apply,← iterate_succ_apply,r,s]

theorem Setup.crossing (b : Setup δ S v z₀ N T D) (e : Rect δ S x p y q)
    (m : x ∈ periodicPts (δ a)) (u : p ∈ periodicPts (δ a))
    (l : y ∈ periodicPts (δ a)) (ne : x ≠ y) (pos : 0 < k)
    (r : (δ a)^[k] x = x) (s : (δ a)^[k] y = y)
    (cheap : MeetBy δ (D+v.length) x p) (time : k+(D+v.length) ≤ L) :
    MeetBy δ L (δ a x) (δ a p) := by
  have j := (bijOn_periodicPts (δ a)).injOn
  by_cases returnP : (δ a)^[k] p = p
  · exact back_one cheap pos r returnP time
  have diff : δ a p ≠ δ a ((δ a)^[k] p) :=
    fun h ↦ returnP (j (periodic_step u _) u h.symm)
  have d : δ a x ≠ δ a y := fun h ↦ ne (j m l h)
  have w := e.pow a k
  rw [r,s] at w
  have h₁ : SameDiff δ S (δ a x) (δ a y) (δ a q) (δ a p) := ⟨d,e.act [a]⟩
  have h₂ : SameDiff δ S (δ a x) (δ a y) (δ a ((δ a)^[k] q)) (δ a ((δ a)^[k] p)) :=
    ⟨d,w.act [a]⟩
  rcases b.matching h₁ h₂ diff with c|c
  · exact c.extend (by omega)
  apply via_repeat (a:=a) _ time
  rw [← iterate_succ_apply,← iterate_succ_apply,iterate_succ_apply',iterate_succ_apply',r]
  exact c

theorem Setup.cyclic (b : Setup δ S v z₀ N T D) (e : Rect δ S x p y q)
    (m : x ∈ periodicPts (δ a)) (u : p ∈ periodicPts (δ a))
    (l : y ∈ periodicPts (δ a)) (z : q ∈ periodicPts (δ a))
    (ne : x ≠ y) (d : x ≠ q)
    (cheap : MeetBy δ (D+v.length) x p) (lim : Fintype.card Q ^ 5 ≤ h^3) :
    MeetBy δ (h+(D+v.length)) (δ a x) (δ a p) := by
  obtain ⟨k,f,r,t,s⟩ := e.early b.sep m u l z lim
  rcases s with s|s|s
  · exact back_one cheap f t s (by omega)
  · exact b.crossing e m u l ne f t s cheap (by omega)
  exact b.crossing e.right m u z d f t s cheap (by omega)

#print axioms Setup.cyclic

end Cerny151
