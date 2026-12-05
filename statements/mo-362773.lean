import Mathlib

/-!
# A bound for a product at primitive roots of unity

Source: https://mathoverflow.net/questions/362773
Credit: @harryxo

The postscript asks for an upper bound on the normalized logarithm of the
reciprocal of the product in the question, allowing dependence on the
coefficients of the rational polynomial.

Formalization notes:
* The product ranges over the complex primitive roots of order `m`.
  Raising the chosen primitive root to the units modulo `m` lists exactly
  these roots, each once.
* `normalizedLog` uses the expanded logarithmic formula in the source.
  The statement also asserts strict positivity of the product.
* The bound depends on a nonzero integer `d` clearing the coefficients of
  `f`. The bound is `2 log |d| + log 2`, uniformly in the natural index.
-/

open Polynomial

namespace OMA.S_mo_362773

noncomputable def difference (f : ℚ[X]) (n : ℕ) (z : ℂ) : ℂ :=
  (aeval z f) ^ ((2 : ℕ) ^ (n + 1)) - (aeval (z ^ 2) f) ^ ((2 : ℕ) ^ n)

noncomputable def rootProduct (m : ℕ) (f : ℚ[X]) (n : ℕ) : ℝ :=
  ∏ z ∈ primitiveRoots m ℂ, ‖difference f n z‖

noncomputable def normalizedLog (m : ℕ) (f : ℚ[X]) (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) * Real.log 2 - Real.log (rootProduct m f n) / (m.totient : ℝ)) /
    (2 : ℝ) ^ n

theorem main : ∀ (m : ℕ), 0 < m → Odd m → ∀ (f : ℚ[X]), f.natDegree < m →
    ∀ ζ : ℂ, IsPrimitiveRoot ζ m → ‖aeval ζ f‖ = 1 →
      (∀ k : ℕ, 0 < k → (aeval ζ f) ^ k ≠ 1) →
      ∃ (d : ℤ) (g : ℤ[X]), d ≠ 0 ∧
        g.map (algebraMap ℤ ℚ) = C (d : ℚ) * f ∧
        ∀ n : ℕ, 0 < rootProduct m f n ∧
          normalizedLog m f n ≤ 2 * Real.log |(d : ℝ)| + Real.log 2 := by
  sorry

end OMA.S_mo_362773
