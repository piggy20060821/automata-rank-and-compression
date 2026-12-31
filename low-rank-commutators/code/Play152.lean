/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Zero152

/-!
# Every choice in the game comes from whole letters in the original alphabet
-/

@[expose] public section

noncomputable section

namespace Cerny152

open Finset Cerny104 Cerny105 Cerny123 Cerny137 Cerny149 Cerny151

open scoped Classical
universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V M j s t r q W : ℕ} {b ε : ℝ}
    {I : Finset (Finset Q)} {f : Q → ℝ} {𝒢 : ℕ → Finset Q → Prop}

open Cerny110

theorem play (sc : TransitiveAction δ) (ne : S.Nonempty) (col : collapse δ v S z)
    (req : Required δ S J) (rig : Rigid δ S U V)
    (dt : Fintype.card Q - 1 ≤ T) (cost : Fintype.card Q - 1 + v.length ≤ B)
    (time : D+T ≤ J) (limit : D+T+v.length ≤ V) :
    Game (Seen δ S T) (Ready δ B D) where
  down := by
    rintro n m R e ⟨w,c,rfl⟩
    exact ⟨w,(Nat.add_le_add_left (Nat.mul_le_mul_right B e) _).trans c,rfl⟩
  cover := by
    intro x
    obtain ⟨u,c,l⟩ := Cerny149.cover sc ne x
    exact ⟨_,⟨u,c.trans dt,rfl⟩,l⟩
  hits := by
    rintro n R ⟨w,c,rfl⟩ C ⟨u,l,rfl⟩
    obtain ⟨x,m⟩ := req (w++u) (by rw [List.length_append];omega)
    exact ⟨_,run_mem (mem_univ x) δ w,Cerny149.mem_inv.mpr
      (by simpa only [run_cat,Function.comp_apply] using m)⟩
  select := by
    rintro n R x ⟨w,c,rfl⟩ h
    obtain ⟨p,rfl⟩ := in_range.mp h
    obtain ⟨u,l,e⟩ := sc.short z p
    obtain ⟨y,r⟩ := ne
    rw [Nat.succ_mul] at c
    let w' := v++(u++w)
    have p' : w'.length+n*B ≤ D := by
      simp only [w',List.length_append]
      omega
    refine ⟨out δ w',⟨w',p',rfl⟩,?_,?_,?_⟩
    · exact (left_sub δ v (u++w)).trans (left_sub ..)
    · exact in_range.mpr ⟨y,by
        simp only [w',run_cat,Function.comp_apply,col y r,e]⟩
    rintro C ⟨t,b,rfl⟩ s x m f
    have h : run δ (u++w) z = run δ w p := by rw [run_cat,Function.comp_apply,e]
    rw [← h] at s ⊢
    refine rig.iso (w:=u++w) (t:=t.length+v.length) col m ?_ ?_
    · exact ⟨t++v,by rw [List.length_append],(col.inv t _ s).trans (col.inv t _ f).symm⟩
    rw [List.length_append]
    omega

theorem sparse_push (s : Sparse (Seen δ S T) R K) (w : List A) (b : w.length+U ≤ T) :
    Sparse (Seen δ S U) (go δ R w) K := by
  rintro C ⟨u,l,rfl⟩
  have m : Seen δ S T (inv δ S (w++u)) := ⟨_,by rw [List.length_append];omega,rfl⟩
  let Z := R.filter (fun z ↦ z ∈ inv δ S (w++u))
  have sub : (go δ R w).filter (fun z ↦ z ∈ inv δ S u) ⊆ go δ Z w := by
    intro x t
    obtain ⟨v,q⟩ := mem_filter.mp t
    obtain ⟨y,r,rfl⟩ := mem_go.mp v
    exact run_mem (U:=Z) (mem_filter.mpr
      ⟨r,by rw [inv_cat,Cerny149.mem_inv]; exact q⟩) δ w
  exact (card_le_card sub).trans ((go_le ..).trans (s m))

#print axioms play
#print axioms sparse_push

end Cerny152
