import Mathlib

/-!
# Haar averaging makes a compact group action on a convex body isometric

Source: https://mathoverflow.net/questions/102080
Credit: @marcusbuffett
-/

open MeasureTheory

namespace OMA.S_mo_102080

/-- Inverse orbit maps give an affine, topological embedding into a Hilbert
space. Transporting the action to its image gives an isometric action. -/
theorem main :
    ∀ {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (B : Set H) (hB : Convex ℝ B) (_ : IsCompact B)
      [MulAction G B] [ContinuousSMul G B]
      (hAff : ∀ (g : G) (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        (z : H) = a • (x : H) + b • (y : H) →
        ((g • z : B) : H) = a • ((g • x : B) : H) + b • ((g • y : B) : H)),
      ∃ e : B → Lp H 2 (Measure.haar : Measure G),
        Continuous e ∧ Function.Injective e ∧
        (∀ (x y z : B) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
          (z : H) = a • (x : H) + b • (y : H) →
          e z = a • e x + b • e y) ∧
        (∀ (g : G) (x y : B), dist (e (g • x)) (e (g • y)) = dist (e x) (e y)) := by
  sorry

end OMA.S_mo_102080
