/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import RigidExpand156

/-!
# The extra label may be chosen on the current physical image
-/

@[expose] public section

noncomputable section

namespace Cerny156.Rigid

open Finset Cerny104 Cerny105 Cerny110 Cerny112 Cerny151 Cerny154

variable {Q A : Type*} [Fintype Q] [DecidableEq Q] {δ : A → Q → Q}
  {𝒞 : Finset Q → Prop} {W B Y : Finset Q} {a b x y z : Q} {u p v q w : List A}
  {h j k L H M U t s c d n r : ℕ}

/-- If the pair has only one remaining representative after the actual
history, that label is held, hence no low-price edge to any survivor can
exist. The other case uses the ordinary least-price predecessor. -/
theorem anchored_parent (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {x,y}) (non : Y.Nonempty) (orig : Y ⊆ out δ p)
    (budget : (p ++ (u ++ q)).length + M ≤ L) :
    ∃ z ∈ Y, ∃ c, (c = x ∨ c = y) ∧ c ∈ out δ (p ++ (u ++ q)) ∧
      ∀ w ∈ Y, ∀ j ≤ M, Mutual δ h L j (run δ (u ++ q) w) c →
        Mutual δ h L ((u ++ q).length+j) z w := by
  have one (a b : Q) (ab : B ∩ out δ q ⊆ {a,b})
      (miss : b ∉ out δ (p ++ (u ++ q))) : Held δ h (p ++ (u ++ q)) a := by
    apply g.last_pin use (by omega)
    intro z iz ne i
    have sub : out δ (p ++ (u ++ q)) ⊆ out δ q := by
      rw [← List.append_assoc, out_append]; exact go_sub ..
    have m := ab (mem_inter.mpr ⟨iz, sub i⟩)
    exact miss ((mem_singleton.mp ((mem_insert.mp m).resolve_left ne)) ▸ i)
  have never (a : Q) (hold : Held δ h (p ++ (u ++ q)) a) (w : Q) (iw : w ∈ Y)
      (j : ℕ) (jt : j ≤ M) (conf : Mutual δ h L j (run δ (u ++ q) w) a) : False :=
    conf.2 _ (by omega) hold (after (orig iw) _)
  obtain ⟨z, iz, c, side, pass⟩ := parent_physical g use two non u
  by_cases mx : x ∈ out δ (p ++ (u ++ q))
  · by_cases my : y ∈ out δ (p ++ (u ++ q))
    · exact ⟨z, iz, c, side, side.elim (fun e ↦ e.symm ▸ mx) (fun e ↦ e.symm ▸ my),
        fun w iw j _ ↦ pass w iw j⟩
    · exact ⟨z, iz, x, .inl rfl, mx, fun w iw j jl e ↦
        (never x (one x y two my) w iw j jl e).elim⟩
  · have hold := one y x (by rw [pair_comm]; exact two) mx
    exact ⟨z, iz, y, .inr rfl, hold.mem,
      fun w iw j jl e ↦ (never y hold w iw j jl e).elim⟩

/-- A genuine old image covers every old label and the inserted one.
Protection of the old set prevents mergers at the actual cost. -/
theorem anchored_step (g : Window δ 𝒞 h L) (use : 𝒞 B)
    (two : B ∩ out δ q ⊆ {x,y}) (non : Y.Nonempty) (orig : Y ⊆ out δ p)
    (budget : (p ++ (u ++ q)).length + M ≤ L) (within : t ≤ M)
    (safe : SafeSet δ h L ((u ++ q).length+t) Y)
    (clear : ∀ z, ¬ Mutual δ h L t z z)
    (mx : x ∉ go δ Y (u ++ q)) (my : y ∉ go δ Y (u ++ q)) :
    ∃ z ∈ Y, ∃ c, (c = x ∨ c = y) ∧
      insert c (go δ Y (u ++ q)) ⊆ out δ (p ++ (u ++ q)) ∧
      (insert c (go δ Y (u ++ q))).card = Y.card + 1 ∧
      SafeSet δ h L t (insert c (go δ Y (u ++ q))) ∧
      ∀ w ∈ Y, ∀ j ≤ M, Mutual δ h L j (run δ (u ++ q) w) c →
        Mutual δ h L ((u ++ q).length+j) z w := by
  obtain ⟨z, iz, c, side, present, parent⟩ := anchored_parent g use two non orig budget
  have miss : c ∉ go δ Y (u ++ q) := by rcases side with rfl | rfl <;> assumption
  have inj : Set.InjOn (run δ (u ++ q)) ↑Y := by
    intro i ii j ij eq
    by_contra ne
    exact safe.keeps g i ii j ij ne (u ++ q) (by omega) eq
  have fresh (v : Q) (iv : v ∈ go δ Y (u ++ q)) (m : Mutual δ h L t v c) : False := by
    obtain ⟨w, iw, rfl⟩ := mem_go.mp iv
    exact safe z iz w iw (parent w iw t within m)
  refine ⟨z, iz, c, side, insert_subset present ?_, ?_, ?_, parent⟩
  · rw [out_append]; exact go_mono _ orig _
  · rw [card_insert_of_notMem miss, go, card_image_of_injOn inj]
  intro a ia b ib m
  rcases mem_insert.mp ia with rfl | i <;> rcases mem_insert.mp ib with rfl | j
  · exact clear _ m
  · exact fresh _ j m.flip
  · exact fresh _ i m
  · obtain ⟨e, ie, rfl⟩ := mem_go.mp i
    obtain ⟨f, jf, rfl⟩ := mem_go.mp j
    exact safe e ie f jf m.pull

#print axioms anchored_parent
#print axioms anchored_step

end Cerny156.Rigid
