import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Squarefree.Basic

/-!
# A062693. Congruent-number curves of rank three

Source: https://oeis.org/A062693 (OEIS Foundation, CC BY-SA 4.0).
Credit: @speech115

The OEIS entry lists consecutive terms at indices 0 through 34. We state
the conjectured classification through the last tabulated value. For positive
squarefree n, the rational change (X,Y) = (n*x,n²*y) takes the source model
n*y² = x³ - x to the Weierstrass equation Y² = X³ - n²*X.
-/

namespace OMA.S_oeis_a062693

def curve (n : ℕ) : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -(n : ℚ)^2, 0⟩

def entries : List ℕ :=
  [1254, 2605, 2774, 3502, 4199, 4669, 4895, 6286, 6671, 7230, 7766, 8005, 9015,
   9430, 9654, 10199, 10549, 11005, 11029, 12166, 12270, 12534, 12935, 13317,
   14965, 15655, 16151, 16206, 16887, 17958, 18221, 19046, 19726, 20005, 20366]

theorem main : ∀ n : ℕ, 0 < n → n ≤ 20366 →
    (n ∈ entries ↔ Squarefree n ∧ Module.finrank ℤ (curve n).Point = 3) := by
  sorry

end OMA.S_oeis_a062693
