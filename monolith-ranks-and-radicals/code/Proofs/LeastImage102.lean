/-
Copyright (c) 2026 Xinping Su. All rights reserved.
Authors: Xinping Su
-/
module

public import FixedColour102
public import QuotientTrace102

/-!
# Local tests on a least nonconstant image
-/

@[expose] public section

noncomputable section

namespace Cerny102

namespace Action

open Finset Function

variable {Q : Type*} [Fintype Q] [DecidableEq Q] (M : Action Q)

/-- An actual image, with its own type. -/
abbrev Y (f : Q → Q) := ↥(univ.image f)

def land (f : Q → Q) (x : Q) : Y f := ⟨f x, mem_image.mpr ⟨x, mem_univ x, rfl⟩⟩

def localMap (f u : Q → Q) (x : Y f) : Y f := land f (u x)

/-- A transformation of least rank among the nonconstant ones. -/
structure Least (f : Q → Q) : Prop where
  mem : M.mem f
  var : Varies f
  small : ∀ g, M.mem g → Varies g → (univ.image f).card ≤ (univ.image g).card

theorem has_least {s : Q → Q → Prop} (hs : M.Monolith s) : ∃ f, M.Least f := by
  classical
  obtain ⟨x, y, ne, _⟩ := hs.pair
  let S := {f : Q → Q | M.mem f ∧ Varies f}
  have sn : S.Nonempty := ⟨id, M.empty, x, y, ne⟩
  obtain ⟨f, h, low⟩ := Set.exists_min_image S (fun g ↦ (univ.image g).card)
    (Set.toFinite S) sn
  exact ⟨f, h.1, h.2, fun g mg vg ↦ low g ⟨mg, vg⟩⟩

variable {M} {f : Q → Q}

theorem Least.two (hf : M.Least f) : 1 < Fintype.card (Y f) := by
  obtain ⟨x, y, ne⟩ := hf.var
  exact Fintype.one_lt_card_iff.mpr
    ⟨land f x, land f y, fun e ↦ ne (congrArg Subtype.val e)⟩

theorem Least.injective {u : Q → Q} (hf : M.Least f) (mu : M.mem u)
    (vu : Varies (localMap f u)) : Injective (localMap f u) := by
  let g := f ∘ u ∘ f
  have vg : Varies g := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ne⟩ := vu
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact ⟨x, y, fun e ↦ ne (Subtype.ext e)⟩
  have eq : univ.image g = univ.image f := by
    refine eq_of_subset_of_card_le ?_ (hf.small g (M.seq (M.seq hf.mem mu) hf.mem) vg)
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨u (f x), mem_univ _, rfl⟩
  apply Finite.injective_iff_surjective.mpr
  rintro ⟨z, hz⟩
  rw [← eq] at hz
  obtain ⟨x, _, e⟩ := mem_image.mp hz
  exact ⟨land f x, Subtype.ext e⟩

/-- The invariant colouring is obtained using all variable local maps at once.
We freely adjoin the identity for counting, without charging it as a word. -/
theorem Least.colour (hf : M.Least f) (fix : ∀ u, M.mem u → ∃ x, u x = x) :
    ∃ H : Y f → ℂ, Varies H ∧ ∀ u, M.mem u → Varies (localMap f u) →
      ∀ x, H (localMap f u x) = H x := by
  classical
  let G := univ.filter (fun g : Y f → Y f ↦
    g = id ∨ (Injective g ∧ ∃ u, M.mem u ∧ g = localMap f u))
  have iff (g : Y f → Y f) : g ∈ G ↔
      g = id ∨ (Injective g ∧ ∃ u, M.mem u ∧ g = localMap f u) := by simp [G]
  have closed : ∀ g ∈ G, ∀ h ∈ G, h ∘ g ∈ G := by
    intro g hg h hh
    rcases (iff g).mp hg with rfl | ⟨ig, u, mu, rfl⟩
    · exact hh
    rcases (iff h).mp hh with rfl | ⟨ih, v, mv, rfl⟩
    · exact hg
    exact (iff _).mpr (.inr ⟨ih.comp ig, v ∘ f ∘ u, M.seq (M.seq mu hf.mem) mv, rfl⟩)
  have inj : ∀ g ∈ G, Injective g := by
    intro g hg
    rcases (iff g).mp hg with rfl | ⟨i, _⟩
    · exact injective_id
    · exact i
  have fx : ∀ g ∈ G, ∃ x, g x = x := by
    intro g hg
    rcases (iff g).mp hg with rfl | ⟨_, u, mu, rfl⟩
    · obtain ⟨a, _, _⟩ := hf.var
      exact ⟨land f a, rfl⟩
    · obtain ⟨x, hx⟩ := fix (f ∘ u) (M.seq mu hf.mem)
      change f (u x) = x at hx
      refine ⟨land f (u x), Subtype.ext ?_⟩
      change f (u (f (u x))) = f (u x)
      rw [hx, hx]
  obtain ⟨H, vH, hH⟩ := fixed_colour G hf.two ((iff _).mpr (.inl rfl)) closed inj fx
  exact ⟨H, vH, fun u mu vu ↦ hH _ ((iff _).mpr (.inr
    ⟨hf.injective mu vu, u, mu, rfl⟩))⟩

/-- In a simple augmentation algebra with no derangement, every variable local
test is the identity. -/
theorem Least.rigid (o : Q) [IsSimpleRing (M.algebra o)] (hf : M.Least f)
    (fix : ∀ u, M.mem u → ∃ x, u x = x)
    {u : Q → Q} (mu : M.mem u) (vu : Varies (localMap f u)) :
    localMap f u = id := by
  obtain ⟨H, vH, hH⟩ := hf.colour fix
  let h := H ∘ land f
  have vh : Varies h := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ne⟩ := vH
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := mem_image.mp hb
    exact ⟨x, y, ne⟩
  have eq : f = f ∘ u ∘ f := by
    apply M.distinguish_maps o vh hf.mem (M.seq (M.seq hf.mem mu) hf.mem) hf.var
    intro v mv z
    change H (localMap f v (land f z)) = H (localMap f v (localMap f u (land f z)))
    by_cases hv : Varies (localMap f v)
    · rw [hH v mv hv, hH v mv hv, hH u mu vu]
    · exact congrArg H (Classical.byContradiction fun e ↦ hv ⟨_, _, e⟩)
  funext x
  obtain ⟨z, _, hz⟩ := mem_image.mp x.property
  apply Subtype.ext
  change f (u x.val) = x.val
  rw [← hz]
  exact (congrFun eq z).symm

end Action

#print axioms Action.Least.rigid

end Cerny102

