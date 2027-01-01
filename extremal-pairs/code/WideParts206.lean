/-
Copyright (c) 2027 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import WideLine206

/-!
# The fixed-core case forces a single point cycle
-/

@[expose] public section

namespace Cerny206.Wide

open Function

namespace Dial

variable {Q : Type*} {B : Dial Q} {a b x : Q}

theorem Spans.reverse (g : B.Spans a b) : B.Spans b a :=
  fun x y P h ↦ g x y P (fun r s v ↦ h r s v.switch)

namespace Tail

variable {T : B.Tail}

def Outside (T : B.Tail) (x : Q) := ∀ i ≤ T.t, x ≠ T.p i

theorem Outside.fixed [Finite Q] (g : T.Outside x) (h : T.Still) : B.F x = x :=
  h.flat ((T.periodic_iff x).mpr fun i _ hi ↦ g i hi)

theorem Outside.nb (g : T.Outside x) : x ≠ T.b := g 0 (Nat.zero_le _)
theorem Outside.nc (g : T.Outside x) : x ≠ T.c := g 1 T.pos
theorem Outside.nd [Fintype Q] (g : T.Outside x) (n : 5 ≤ Fintype.card Q) : x ≠ T.d :=
  g 2 (T.two n)

theorem Still.no_edge [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (sep : ¬B.Along T.b T.c) (far : T.Outside x) (r : T.Road T.b x) : False := by
  have pre : T.Road (B.F T.c) (B.F x) := by rwa [T.coll,far.fixed h]
  have cx : T.Road T.c x := by
    rcases h.alternatives n with s|s
    · exact h.line_lift n s pre (fun m ↦ m.right.elim far.nb (far.nd n))
    exact h.fan_lift n s pre (fun m ↦ m.right.elim far.nc (far.nd n))
  exact sep (r.flip.together cx.flip sep)

theorem Still.line_short [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (sep : ¬B.Along T.b T.c) (g : T.Line) : T.t ≤ 3 := by
  by_contra! l
  have r := h.path n g (show 1 < T.t by omega)
  have s := h.path n g (show 2 < T.t by omega)
  have t := h.path n g (show 3 < T.t by omega)
  have bc := B.ring_refl T.b T.c
  have be : T.Road T.b T.e := r.transfer bc.flip s sep
  have b4 : T.Road T.b (T.p 4) := by
    apply h.line_lift n g
    · rwa [h.stays,T.step (show 3 < T.t by omega)]
    intro m
    exact m.right.elim (T.unequal l (by decide : 0 < 4)).symm
      (T.unequal l (by decide : 2 < 4)).symm
  exact b4.opposite sep (be.flip.together t sep)

theorem Still.fan_short [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (sep : ¬B.Along T.b T.c) (g : T.Fan) : T.t ≤ 2 := by
  by_contra! l
  have bd := h.star n g (show 1 < T.t by omega)
  have be := h.star n g (show 2 < T.t by omega)
  have ce : T.Road T.c T.e := by
    apply h.fan_lift n g
    · rwa [T.coll,T.step (show 2 < T.t by omega)]
    intro m
    exact m.right.elim (T.unequal l (by decide : 1 < 3)).symm
      (T.unequal l (by decide : 2 < 3)).symm
  exact ce.opposite sep ((B.ring_refl T.b T.c).together be sep)

theorem Still.fan_single [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q)
    (sep : ¬B.Along T.b T.c) (g : T.Fan) (along : B.Along T.b x) : x = T.b := by
  by_contra ne
  have aux (z w : Q) (s : B.Start z w) (r : B.Along T.b z) : z = T.b := by
    obtain ⟨i,hi,rfl⟩ := h.in_tail s
    cases i with
    | zero => rfl
    | succ i => exact ((h.star n g hi).opposite sep r).elim
  obtain ⟨z,w,r,s⟩ := B.has_start ne
  have zz : B.Along T.b z ∧ B.Along T.b w := by
    rcases r.sides with ⟨xz,bw⟩|⟨xw,bz⟩
    · exact ⟨along.trans xz,bw⟩
    exact ⟨bz,along.trans xw⟩
  exact s.ne ((aux _ _ s zz.1).trans (aux _ _ s.flip zz.2).symm)

theorem Still.same [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) :
    B.Along T.b T.c := by
  by_contra sep
  have bound : T.t ≤ 3 := by
    rcases h.alternatives n with g|g
    · exact h.line_short n sep g
    exact (h.fan_short n sep g).trans (by decide)
  obtain ⟨x,xb,xc,xd,xe⟩ := extra n T.b T.c T.d T.e
  have far : T.Outside x := by
    intro i it
    have s : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases s with rfl | rfl | rfl | rfl
    · exact xb
    · exact xc
    · exact xd
    · exact xe
  obtain ⟨y,r⟩ := (h.connected n).edge x
  have bx : B.Along T.b x := by
    rcases r.sides with p | p
    · exact p.1
    exact (h.no_edge n sep far (((h.connected n).complete sep).mpr p.2)).elim
  rcases h.alternatives n with g|g
  · have cx : T.Road T.c x :=
      (((h.connected n).reverse.complete (fun e ↦ sep e.symm)).mpr bx).switch
    have dx : T.Road T.d x := by
      apply h.line_lift n g
      · rwa [T.fall_d n,far.fixed h]
      exact fun m ↦ m.right.elim xb xd
    exact dx.opposite sep
      (((B.ring_refl T.b T.c).flip.together (h.path n g (T.two n)) sep).symm.trans bx)
  exact xb (h.fan_single n sep g bx)

theorem Still.full [Fintype Q] (h : T.Still) (n : 5 ≤ Fintype.card Q) (x : Q) :
    B.Along T.b x := (h.connected n).full (h.same n) x

end Tail
end Dial

#print axioms Dial.Tail.Still.full

end Cerny206.Wide
