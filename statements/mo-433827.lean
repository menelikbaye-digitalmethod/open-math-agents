import Mathlib

/-!
# Exponential Taylor series for multiple variables with linear constraints for coefficients

Source: https://mathoverflow.net/questions/433827
Question by Andi Bauer (MathOverflow, 2022).

Given a nonnegative integer matrix `M : Matrix (Fin m) (Fin n) ℕ` with nonzero columns (so
that `{x : Fin n → ℕ | M *ᵥ x = b}` is finite for every `b : Fin m → ℕ`) and weights
`a : Fin n → ℂ`, we seek to evaluate the constrained multivariate exponential Taylor sum
`S = ∑_{x : M x = b} ∏_i (a_i)^{x_i} / x_i!`.

Formalized here as the conjunction of:
1. The exact `m`-dimensional Fourier-integral representation of `S` over `[0, 2π]^m`.
2. The single-row (`m = 1`, `M = 1`) multinomial specialization, reducing `S` to
   `(∑ i, a i) ^ k / k!`.
-/

namespace OMA.S_mo_433827

open MeasureTheory

/-- Exact Fourier-integral representation and multinomial specialization for constrained
multivariate exponential Taylor series. -/
theorem main :
    (∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℕ),
      (∀ i : Fin n, ∃ j : Fin m, 0 < M j i) →
      ∀ (b : Fin m → ℕ) (a : Fin n → ℂ),
        (∑' x : {x : Fin n → ℕ // M.mulVec x = b},
          ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
        (2 * Real.pi : ℂ) ^ (-(m : ℤ)) *
          ∫ θ in Set.pi Set.univ (fun _ : Fin m => Set.Icc 0 (2 * Real.pi)),
            Complex.exp
              (∑ i : Fin n, a i * Complex.exp (Complex.I * ∑ j : Fin m, (M j i : ℂ) * θ j) -
                Complex.I * ∑ j : Fin m, (b j : ℂ) * θ j)) ∧
    (∀ (n k : ℕ) (a : Fin n → ℂ),
      (∑' x : {x : Fin n → ℕ // (∑ i : Fin n, x i) = k},
        ∏ i : Fin n, a i ^ x.1 i / ((x.1 i).factorial : ℂ)) =
      (∑ i : Fin n, a i) ^ k / (k.factorial : ℂ)) := by
  sorry

end OMA.S_mo_433827
