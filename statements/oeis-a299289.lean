import Mathlib

/-!
# A299289: coordination sequence for the tsi 3D uniform tiling

Source: https://oeis.org/A299289
Credit: @marcusbuffett

Conjectures from Colin Barker (Feb 11 2018), recorded in A299289:
G.f.: (1 + 6*x + 12*x^2 + 6*x^3 + x^4) / ((1 - x)^3*(1 + x));
a(n) = (13*n^2 + 4) / 2 for n > 0 and even; a(n) = (13*n^2 + 3) / 2 for n odd;
a(n) = 2*a(n-1) - 2*a(n-3) + a(n-4) for n > 4.
This file states these four conjectures; the entry's further conjectured e.g.f. is not stated.

The model of the tsi net follows the merged statement of the companion entry
https://oeis.org/A299290 (partial sums of A299289, by @VestigeClub), see also
https://rcsr.net/nets/tsi. The two vertex types in the RCSR translational cell have square
horizontal layers, and the graph-distance shell decomposition is given at
https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/StatisticalMechanics/TsiCoordinationSequence.html.
At positive radius r the central layer has 4r vertices, the two interior layers of absolute
height h each have 4r-2h vertices, and each extreme layer is a rectangle of sides floor(r/2)+1
and floor((r+1)/2)+1. Radius zero consists of the origin alone. The generating function is
stated as an equality of formal power series with its denominator cleared.
-/

namespace OMA.S_oeis_a299289

def interiorLayers (r m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1))

/-- A299289(n): the number of vertices at graph distance n in the tsi net. -/
def shell : ℕ → ℚ
  | 0 => 1
  | n + 1 => 4 * ((n : ℚ) + 1) + 2 * interiorLayers (n + 1) n +
      2 * ((((n + 1) / 2 : ℕ) : ℚ) + 1) * ((((n + 2) / 2 : ℕ) : ℚ) + 1)

theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk shell * ((1 - X) ^ 3 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, 0 < n → Even n → shell n = (13 * (n : ℚ) ^ 2 + 4) / 2) ∧
    (∀ n : ℕ, Odd n → shell n = (13 * (n : ℚ) ^ 2 + 3) / 2) ∧
    (∀ n : ℕ, 4 < n → shell n = 2 * shell (n - 1) - 2 * shell (n - 3) + shell (n - 4)) := by
  sorry

end OMA.S_oeis_a299289
