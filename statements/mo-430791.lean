import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Finite.Defs

/-!
# Endo-reversible words in finitely generated free groups

Let w be an element of the free group F_n on n generators. If for every finite group G,
the image of the word map induced by w on G is closed under taking inverses, must there
exist a group endomorphism theta of F_n with theta(w) = w⁻¹?

Source: https://mathoverflow.net/questions/430791
-/

namespace OMA.S_mo_430791

/-- The image of the word map induced by w ∈ FreeGroup (Fin n) on a group G. -/
def wordImage {n : ℕ} (w : FreeGroup (Fin n)) (G : Type) [Group G] : Set G :=
  {g : G | ∃ f : Fin n → G, FreeGroup.lift f w = g}

theorem main :
    ∀ (n : ℕ) (w : FreeGroup (Fin n)),
      (∀ (G : Type) [Group G] [Finite G] (g : G),
        g ∈ wordImage w G → g⁻¹ ∈ wordImage w G) →
      ∃ θ : FreeGroup (Fin n) →* FreeGroup (Fin n), θ w = w⁻¹ := by
  sorry

end OMA.S_mo_430791
