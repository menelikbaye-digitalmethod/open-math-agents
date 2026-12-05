import Mathlib

/-!
# An affine equivalence fixes the ratio of distances to the base field

Kosuke Ishizuka, *An application of the spherical completion to
finite-dimensional normed spaces*, Proposition 2.4.
https://arxiv.org/abs/2412.17385

If an affine image of x over the base field lies in the closed ball about y
of radius the distance from y to that field, the norm of its linear
coefficient equals the ratio of the two distances. The proof uses the
complete base field and the immediate extension property in Section 1.2.
-/

namespace OMA.S_arxiv_2412_17385

theorem main : ∀ (L : Type) [NormedField L] [IsUltrametricDist L] (K : Subfield L)
    [CompleteSpace K] (x y : L) (a b : K),
    (∀ w : L, w ≠ 0 → ∃ k : K, ‖w - (k : L)‖ < ‖w‖) →
    x ∉ K → y ∉ K →
    dist y ((a : L) * x + b) ≤ Metric.infDist y K →
    ‖(a : L)‖ = Metric.infDist y K / Metric.infDist x K := by
  sorry

end OMA.S_arxiv_2412_17385
