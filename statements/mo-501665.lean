import Mathlib

/-!
# Counting pairs of subgroups of ℤ^n whose intersection has given prime power index

Source: https://mathoverflow.net/questions/501665

Let p be a prime, let n be a positive integer and let F(x) = ∏_{i=0}^{n-1} (1 - p^i x). The
post states the claim that for each k ≥ 1 the number of ordered pairs (G, H) of subgroups of
ℤ^n with [ℤ^n : G ∩ H] = p^k is the coefficient of x^k in the formal power series
F(x^2) / F(x)^3, and asks for a simple proof (the poster only knows a roundabout one). As a
remark in the post, the coefficients of 1 / F(x) count the subgroups of ℤ^n of index p^k.

The question has since been answered on MathOverflow with an elementary proof (the lattice
identity [ℤ^n : G ∩ H] · [ℤ^n : G + H] = [ℤ^n : G] · [ℤ^n : H], then grouping pairs by their
sum G + H and using scale invariance); the claim below is thus a theorem to formalize rather
than an open question.

This file states the claim. Since F has constant term 1, the quotient is the product of the
polynomial F(x^2), viewed as a formal power series, with the cube of the multiplicative
inverse of F(x); the coefficient is taken at x^k.
-/

namespace OMA.S_mo_501665

/-- `F p n = ∏_{i=0}^{n-1} (1 - p^i X)` as a polynomial over the rationals. -/
noncomputable def F (p n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range n, (1 - Polynomial.C ((p ^ i : ℕ) : ℚ) * Polynomial.X)

theorem main : ∀ p : ℕ, p.Prime → ∀ n k : ℕ, 0 < n → 0 < k →
    PowerSeries.coeff (R := ℚ) k
        ((↑((F p n).comp (Polynomial.X ^ 2)) : PowerSeries ℚ) *
          (PowerSeries.invOfUnit (↑(F p n) : PowerSeries ℚ)
            (Units.mk0 1 one_ne_zero)) ^ 3) =
      Nat.card {GH : AddSubgroup (Fin n → ℤ) × AddSubgroup (Fin n → ℤ) //
        (GH.1 ⊓ GH.2).relIndex ⊤ = p ^ k} := by
  sorry

end OMA.S_mo_501665
