import Mathlib

/-! Source: https://mathoverflow.net/questions/389251 -/

namespace OMA.S_mo_389251

open scoped BigOperators

/-- Chirp factorization of geometric-point evaluation. The shifted sums on
the right are one cross-correlation of two lists of linear length, so a
single FFT convolution suffices for all output points. -/
theorem main :
    ∀ (n : ℕ) (a : ℕ → ℂ),
      let q := Complex.exp (Complex.I / 2)
      ∀ k < n,
        (∑ j ∈ Finset.range n, a j * Complex.exp (Complex.I * (k : ℂ)) ^ j) =
          (∑ j ∈ Finset.range n, (a j / q ^ (j ^ 2)) * q ^ ((k + j) ^ 2)) /
            q ^ (k ^ 2) := by sorry

end OMA.S_mo_389251
