import Mathlib

/-!
# Smooth maps with nowhere full rank and small image

Source: https://mathoverflow.net/questions/381054
Credit: @sjortiz

We use Hausdorff, second-countable smooth real manifolds without boundary.
Full rank means rank equal to the domain dimension, or equivalently an
injective differential. The domain is taken to be nonempty so that its
dimension is defined independently of a choice of model for the empty type.
-/

namespace OMA.S_mo_381054

open scoped Manifold ContDiff

universe u

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The image is contained in a smooth image of strictly smaller dimension. -/
def HasSmallImage (w m : ℕ) {W M : Type u}
    [TopologicalSpace M] [ChartedSpace (Coordinates m) M] (f : W → M) : Prop :=
  ∃ (t : ℕ) (T : Type u) (_ : TopologicalSpace T) (_ : T2Space T)
    (_ : SecondCountableTopology T) (_ : ChartedSpace (Coordinates t) T)
    (_ : IsManifold (𝓡 t) ∞ T) (g : T → M),
    t < w ∧ ContMDiff (𝓡 t) (𝓡 m) ∞ g ∧ Set.range f ⊆ Set.range g

theorem main :
    ∀ (w m : ℕ) (W M : Type u) [Nonempty W]
      [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
      [ChartedSpace (Coordinates w) W] [IsManifold (𝓡 w) ∞ W]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Coordinates m) M] [IsManifold (𝓡 m) ∞ M]
      (f : W → M),
      ContMDiff (𝓡 w) (𝓡 m) ∞ f →
      (∀ x : W, ¬ Function.Injective (mfderiv (𝓡 w) (𝓡 m) f x)) →
      HasSmallImage w m f := by
  sorry

end OMA.S_mo_381054
