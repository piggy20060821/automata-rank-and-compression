/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import Adjust151

/-!
# The space of tests distinguishes any vertex lost on the left
-/

@[expose] public section

noncomputable section

namespace Cerny151

open Finset Cerny104 Cerny105 Cerny110 Cerny123 Cerny137 Cerny149

universe uQ
variable {Q : Type uQ} {A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
    {X Y S F C E P R : Finset Q} {x y z p q i j r t : Q} {u v w : List A} {a : A}
    {n m k h d H L B J K D T G N U V : ℕ} {f g : Q → ℝ}


/-- Extending a partial factorization detects a deletion without needing its preimage
to be a singleton. -/
theorem residual (b : Window δ S N T) (l : Lifts δ S w) (c : Patch δ S w)
    (m : x ∈ out δ w) (h : x ∉ out δ (a::w)) :
    ∃ g ∈ zone δ S, g x ≠ 0 ∧ ∀ y ∈ out δ (a::w), g y = 0 := by
  obtain ⟨p,rfl⟩ := in_range.mp m
  have miss (i : Q) (hi : i ∈ out δ [a]) : run δ w i ≠ run δ w p := by
    obtain ⟨j,rfl⟩ := in_range.mp hi
    exact fun e ↦ h (in_range.mpr ⟨j,e⟩)
  have k : p ∉ out δ [a] := fun j ↦ miss p j rfl
  obtain ⟨q,d,t,g,u,e,v⟩ := b.hole_vector k
  let F (y : Q) := if y = run δ w p then g p else 0
  have s (i : Q) (r : i ≠ q) : g i = F (run δ w i) := by
    by_cases hi : i ∈ out δ [a]
    · simp [F,e _ hi,miss _ hi]
    rw [(b.loss.holes k t d hi).resolve_right r]
    simp [F]
  obtain ⟨G,eq,_⟩ := c u F q s
  obtain ⟨f,j,r⟩ := l (f:=G) (by rwa [eq])
  have a₀ (i : Q) : f (run δ w i) = g i :=
    (r _ (in_range.mpr ⟨i,rfl⟩)).trans (congrFun eq i)
  refine ⟨f,j,by rwa [a₀],?_⟩
  intro y hy
  obtain ⟨i,rfl⟩ := in_range.mp hy
  rw [run_cons,a₀]
  exact e.on_key i

theorem Window.another (b : Window δ S N T) (cost : w.length ≤ N)
    (m : x ∈ out δ w) (h : x ∉ out δ (a::w))
    (mem : g ∈ zone δ S) (ne : g x ≠ 0)
    (zero : ∀ y ∈ out δ (a::w), g y = 0) :
    ∃ y ∈ out δ w, y ≠ x ∧ y ∉ out δ (a::w) := by
  obtain ⟨p,mp,y,my,z,mz,r⟩ := b.missing cost a m h
  by_contra! no
  have sq := r.rect b.deep _ mem
  rw [zero p (no p mp r.distinct.xp.symm),zero y (no y my r.distinct.xy.symm),
    zero z (no z mz r.distinct.xz.symm)] at sq
  exact ne (by simpa using sq)

theorem paired_step (b : Window δ S N T) (cost : (w++[a]).length ≤ N)
    (l : Lifts δ S w) (c : Patch δ S w)
    (act : Paired δ S (w++[a])) (i : A)
    (k : Folds δ S a x p y q) (m : x ∈ out δ (i::w)) (n : y ∈ out δ (i::w)) :
    p ∈ out δ (i::w) := by
  have s : out δ (i::w) ⊆ out δ w := left_sub _ [i] _
  have hp := act rfl k (s m) (s n)
  have hq := act rfl k.swap (s n) (s m)
  by_contra t
  obtain ⟨g,mem,v,r⟩ := residual b l c hp t
  have sq := k.rect _ mem
  rw [r _ m,r _ n,zero_add,zero_add] at sq
  have u : q ∉ out δ (i::w) := fun z ↦ v (sq.trans (r _ z))
  obtain ⟨f,d,e⟩ := b.lift k.four.xy k.one _ mem ((r _ m).trans (r _ n).symm)
  have eq (z : Q) : f (δ a z) = g z := congrFun e z
  have hit : δ a p ∈ out δ (w++[a]) := by
    rw [out_append]
    exact run_mem hp δ [a]
  have no : ∀ z ∈ out δ (i::(w++[a])), f z = 0 := by
    intro z j
    change z ∈ out δ ((i::w)++[a]) at j
    rw [out_append] at j
    obtain ⟨r',h,rfl⟩ := mem_go.mp j
    exact (eq r').trans (r _ h)
  have nz : f (δ a p) ≠ 0 := by rwa [eq]
  obtain ⟨z,hz,dz,miss⟩ := b.another cost hit (fun z ↦ nz (no _ z)) d nz no
  rw [out_append] at hz
  obtain ⟨j,mj,rfl⟩ := mem_go.mp hz
  have nj : j ∉ out δ (i::w) := by
    intro e'
    apply miss
    change _ ∈ out δ ((i::w)++[a])
    rw [out_append]
    exact run_mem e' _ _
  rcases two_lost s (b.loss.left i w) hp t hq u k.four.pz mj nj with rfl|rfl
  · exact dz rfl
  exact dz k.two.symm

#print axioms paired_step

end Cerny151
