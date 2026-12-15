/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Sandwich104

/-!
# Extracting a one-sided collision in a two-sided ideal of a finite monoid
-/

@[expose] public section

noncomputable section

namespace Cerny104

namespace Sandwich
variable {P : Type*} [Monoid P]

def TwoSided (T : Set P) : Prop := ∀ x ∈ T, ∀ u v, u * x * v ∈ T

def Inside (a b : P) : Prop := ∃ l r, a = l * b * r

def Join (a b : P) : Set P := {z | Inside z a ∨ Inside z b}

lemma inside_refl (a : P) : Inside a a := ⟨1,1,by simp⟩

lemma inside_trans {a b c : P} (ab : Inside a b) (bc : Inside b c) : Inside a c := by
  obtain ⟨u,v,rfl⟩ := ab
  obtain ⟨l,r,rfl⟩ := bc
  exact ⟨u*l,r*v,by simp [mul_assoc]⟩

lemma join_ideal (a b : P) : TwoSided (Join a b) := by
  intro z hz u v
  have h : Inside (u*z*v) z := ⟨u,v,rfl⟩
  exact Or.imp (inside_trans h) (inside_trans h) hz

lemma join_le {T : Set P} (ht : TwoSided T) {a b : P} (ha : a ∈ T) (hb : b ∈ T) :
    Join a b ⊆ T := by
  intro z hz
  rcases hz with ⟨u,v,rfl⟩|⟨u,v,rfl⟩
  · exact ht a ha u v
  · exact ht b hb u v

lemma joins_top {x y a b : P} (hx : x ∈ Join (x*a*y) (x*b*y))
    (hy : y ∈ Join (x*a*y) (x*b*y)) :
    (Inside x (x*a*y) ∧ Inside y (x*a*y)) ∨ (Inside x (x*b*y) ∧ Inside y (x*b*y)) := by
  have l (c : P) : Inside (x*c*y) x := ⟨1,c*y,by simp [mul_assoc]⟩
  rcases hx with h|h
  · left
    refine ⟨h,?_⟩
    rcases hy with g|g
    · exact g
    exact inside_trans g (inside_trans (l b) h)
  right
  refine ⟨h,?_⟩
  rcases hy with g|g
  · exact inside_trans g (inside_trans (l a) h)
  exact g

variable [Finite P]

theorem sandwich_returns (T : Test P) {a b x y : P} (h : T.r a b)
    (hx : Inside x (x*a*y)) (hy : Inside y (x*a*y)) : x*a*y = x*b*y := by
  obtain ⟨p,q,hp⟩ := hx
  obtain ⟨d,f,hd⟩ := hy
  have he : x*a*y = p*(x*a*y)*q*a*(d*(x*a*y)*f) := by rw [← hp,← hd]
  have eq := corner_step T h he
  rw [← hp, ← hd] at eq
  exact eq

theorem sandwich_minimal (T : Test P) (h : ∃ a b, a ≠ b ∧ T.r a b) :
    ∃ U : Set P, TwoSided U ∧ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ T.r a b ∧
      ∀ x ∈ U, ∀ y ∈ U, x*a*y = x*b*y := by
  let family : Set (Set P) := {U | ∃ a b, a ≠ b ∧ T.r a b ∧ U = Join a b}
  obtain ⟨a₀,b₀,h₀,r₀⟩ := h
  have nonempty : family.Nonempty := ⟨Join a₀ b₀,a₀,b₀,h₀,r₀,rfl⟩
  obtain ⟨U,mem,small⟩ := (Set.toFinite family).exists_minimal nonempty
  obtain ⟨a,b,ne,rab,rfl⟩ := mem
  have ha : a ∈ Join a b := Or.inl (inside_refl _)
  have hb : b ∈ Join a b := Or.inr (inside_refl _)
  refine ⟨_,join_ideal a b,a,ha,b,hb,ne,rab,?_⟩
  intro x hx y hy
  by_contra contra
  have eq : Join a b ⊆ Join (x*a*y) (x*b*y) :=
    small (show Join (x*a*y) (x*b*y) ∈ family from ⟨_,_,contra,T.cut rab x y,rfl⟩)
      (join_le (join_ideal a b) (join_ideal a b a ha x y) (join_ideal a b b hb x y))
  rcases joins_top (eq hx) (eq hy) with k|k
  · exact contra (sandwich_returns T rab k.1 k.2)
  exact contra (sandwich_returns T (T.symm rab) k.1 k.2).symm

/-- Neither the monoid nor its ideal need be a semigroup of matrices in this statement. -/
theorem one_side (T : Test P) (h : ∃ a b, a ≠ b ∧ T.r a b) :
    ∃ U : Set P, TwoSided U ∧ ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ T.r a b ∧
        ((∀ y ∈ U, y*a = y*b) ∨ (∀ y ∈ U, a*y = b*y)) := by
  obtain ⟨U,ht,a,ha,b,hb,ne,rab,he⟩ := sandwich_minimal T h
  by_cases g : ∀ x ∈ U, x*a = x*b
  · exact ⟨U,ht,a,ha,b,hb,ne,rab,Or.inl g⟩
  push Not at g
  obtain ⟨x,hx,hne⟩ := g
  have hr := T.cut rab x 1
  rw [mul_one,mul_one] at hr
  exact ⟨U,ht,x*a,by simpa using ht a ha x 1,x*b,by simpa using ht b hb x 1,
    hne,hr,Or.inr (he x hx)⟩

#print axioms one_side

end Sandwich

end Cerny104

