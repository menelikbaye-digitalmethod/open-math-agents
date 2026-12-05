import Mathlib

/-!
# OEIS A182319: upper triangular 0-1 matrices with n ones, k on the diagonal, no zero row

Source: https://oeis.org/A182319
Credit: Sudharsan Rajendiran

T(n,k) (1 <= k <= n) counts upper triangular matrices (of any size) with entries from {0,1} having
n 1's in total, with k 1's on the main diagonal and at least one nonzero entry in each row.
Peter Bala conjectured (Apr 24 2012): with
F(x,t) = 1 - (1-t)(1 - (1-xt) + (1-xt)(1-x^2 t) - (1-xt)(1-x^2 t)(1-x^3 t) + ...),
F(1+x, 1+xt) = 1 + Sum_{n>=1} Sum_{k} T(n,k) x^n t^k.

Formalization. After the substitution, 1 - t becomes -xt and every factor 1 - (1+x)^i (1+xt) has zero
constant term in x, so the j-th product is O(x^j) and the alternating sum converges x-adically:
F(1+x, 1+xt) = 1 + xt * Sum_{j>=0} (-1)^j Prod_{i=1..j} (1 - (1+x)^i (1+xt)).
We work in power series in x over ℚ[t] and state the conjecture coefficientwise for n >= 1 (the
constant term is 1 on both sides): for every truncation length J >= n, the coefficient of x^n of
xt * Sum_{j<J} (...) equals Sum_k T(n,k) t^k. (This includes the claim that these coefficients are
already stable from J = n on.)

Conventions: a matrix of size m is M : Fin m → Fin m → Bool (true = 1); since every row contains a 1,
the size is at most n, so T(n,k) sums over sizes m <= n.
-/

namespace OMA.S_oeis_a182319

/-- T(n,k): upper triangular 0-1 matrices of any size with n ones in total, k ones on the main
diagonal, and at least one 1 in every row. -/
def T (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1),
    ((Finset.univ : Finset (Fin m → Fin m → Bool)).filter (fun M =>
      (∀ i j, M i j = true → i ≤ j) ∧ (∀ i, ∃ j, M i j = true) ∧
      (Finset.univ.filter (fun p : Fin m × Fin m => M p.1 p.2 = true)).card = n ∧
      (Finset.univ.filter (fun i => M i i = true)).card = k)).card

/-- The variable t, as a constant power series in x over ℚ[t]. -/
noncomputable def t : PowerSeries (Polynomial ℚ) := PowerSeries.C Polynomial.X

/-- The truncation x t * Sum_{j<J} (-1)^j Prod_{i=1..j} (1 - (1+x)^i (1+xt)) of F(1+x,1+xt) - 1. -/
noncomputable def G (J : ℕ) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.X * t * ∑ j ∈ Finset.range J,
    (-1 : PowerSeries (Polynomial ℚ)) ^ j *
      ∏ i ∈ Finset.Icc 1 j, (1 - (1 + PowerSeries.X) ^ i * (1 + PowerSeries.X * t))

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ J : ℕ, n ≤ J →
      PowerSeries.coeff n (G J) =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℚ) * Polynomial.X ^ k := by
  sorry

end OMA.S_oeis_a182319
