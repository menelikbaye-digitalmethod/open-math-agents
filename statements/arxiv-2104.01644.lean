import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2104_01644

/-- Robbins numbers with index equal to the order of the alternating
sign matrix, using the usual product formula. -/
def robbins (n : ℕ) : ℚ :=
  ∏ i ∈ Finset.range n, ((3 * i + 1).factorial : ℚ) / ((n + i).factorial : ℚ)

/-- The coefficients of the normalized revert transform, using Lagrange
inversion. The series `g` is the reciprocal of `Ã` in Section 10. -/
noncomputable def revertCoeff (g : PowerSeries ℚ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (g ^ (n + 1)) / (n + 1 : ℕ)

abbrev Bivariate := MvPowerSeries (Fin 2) ℚ

/-- The signed entries of the amalgamation in Section 11, whose unsigned
series is specified by the rational generating function in that section. -/
noncomputable def signedEntry (b : Bivariate) (i j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j) b

/-- Barry's Conjectures 32 and 33.
In the first determinant, substituting `ix` multiplies entry `jk` by
`i ^ (j + k)`, so the equivalent rational determinant has the explicit
sign `(-1) ^ ((n + 1).choose 2)`. The term with index `n` uses a
matrix of size `n + 1`, as in the paper’s Hankel transform.
Source: https://arxiv.org/html/2104.01644 -/
theorem main :
    (∃ f g : PowerSeries ℚ,
      let x : PowerSeries ℚ := PowerSeries.X
      f * (1 + x + x ^ 2 * f) = 1 ∧
      g * (1 + x ^ 2 * f) = 1 + x ^ 2 * f - x ^ 2 ∧
      ∀ n : ℕ, (Matrix.of (fun i j : Fin (n + 1) => revertCoeff g (i.val + j.val))).det =
        (-1 : ℚ) ^ (n + 1).choose 2 * robbins n) ∧
    (∃ b : Bivariate,
      let x : Bivariate := MvPowerSeries.X 0
      let y : Bivariate := MvPowerSeries.X 1
      (1 - x - y + 3 * x * y - x * y ^ 2 - x ^ 2 * y + x ^ 2 * y ^ 2) * b =
        1 + x * y ∧
      ∀ n : ℕ, (Matrix.of (fun i j : Fin (n + 1) => signedEntry b i.val j.val)).det =
        robbins n) := by
  sorry

end OMA.S_arxiv_2104_01644
