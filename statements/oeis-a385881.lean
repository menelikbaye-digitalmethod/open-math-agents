import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# OEIS A385881

Source: https://oeis.org/A385881
Credit: @brennanmceachran

For n ≥ 43 the entry uses the analytic rank of y² = x³ − nx − n
to predict its algebraic rank over ℚ. The published table ends at n = 99.
-/

namespace OMA.S_oeis_a385881

def curve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ), -(n : ℚ)⟩

noncomputable def algebraicRank (n : ℕ) : ℕ := Module.finrank ℤ (curve n).Point

/-- The published values at indices 43 through 99, in increasing index order. -/
def publishedTail : List ℕ :=
  [0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 2, 0, 2, 0, 0,
   0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 1, 0,
   0, 0, 0, 0, 1, 1, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 1, 2, 1]

theorem main :
    (∀ n : ℕ, 43 ≤ n → ∃ L : ℂ → ℂ, Meromorphic L ∧
      (∀ s : ℂ, 3 / 2 < s.re → L s = (curve n).LSeries s) ∧
      meromorphicOrderAt L 1 = algebraicRank n) ∧
    (∀ i : Fin publishedTail.length, algebraicRank (43 + i.val) = publishedTail.get i) := by
  sorry

end OMA.S_oeis_a385881
