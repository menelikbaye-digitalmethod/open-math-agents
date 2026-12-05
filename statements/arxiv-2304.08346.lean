import Mathlib

/-!
Aaron J. Tyrrell, "A Rigidity Result for Minimal Rotation Hypersurfaces
of 5D Spaces of Constant Curvature", arXiv:2304.08346.
https://arxiv.org/abs/2304.08346

The abstract conjectures an extension of Theorem 2.1 to other dimensions.
We state the pointwise spectral form of the extension. The principal
curvatures of a minimal hypersurface sum to zero. In hypersurface dimension
at least three, the rotational equality criterion is that all but at most
one principal curvature agree (do Carmo and Dajczer, Corollary 4.4).
https://doi.org/10.1090/S0002-9947-1983-0694383-X
Applying the result throughout a hypersurface gives the identically zero
criterion. The higher-dimensional quartic recovers the coefficient 7/12 in
dimension four. In dimension three the invariant uses squared triple
discriminants, since the normalized fourth moment is constant there.
-/

open scoped BigOperators

noncomputable section

namespace OMA.S_arxiv_2304_08346

def invariant {n : ℕ} (k : Fin n → ℝ) : ℝ :=
  if n = 3 then
    -(∑ i, ∑ j, ∑ l, (k i - k j)^2 * (k j - k l)^2 * (k l - k i)^2)
  else
    (∑ i, k i ^ 4) -
      (((n : ℝ)^2 - 3 * n + 3) / ((n : ℝ) * (n - 1))) * (∑ i, k i ^ 2)^2

/-- The curvature rigidity inequality in every hypersurface dimension at least three. -/
theorem main : ∀ (n : ℕ) (_ : 3 ≤ n) (k : Fin n → ℝ), (∑ i, k i = 0) →
    invariant k ≤ 0 ∧ (invariant k = 0 ↔
      ∃ i : Fin n, ∃ c : ℝ, ∀ j : Fin n, j ≠ i → k j = c) := by sorry

end OMA.S_arxiv_2304_08346
