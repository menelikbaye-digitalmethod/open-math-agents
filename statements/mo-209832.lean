import Mathlib

/-!
# Does the product over all n of (1 - chi(n)/n^s)^(-1) converge for non-principal characters for Re(s) > 1/2?

Source: https://mathoverflow.net/questions/209832
Credit: @xor2k

The question (title: Does $\prod_{n=2}^{\infty} \left(\frac {1}{1-\frac{\chi_k(n)}{n^s}} \right)$
converge for non-principal characters for all $\Re(s) > \frac12$?) defines

  $$N(s,\chi_k)=\prod_{n=2}^{\infty} \left(\frac {1}{1-\dfrac{\chi_k(n)}{n^s}} \right)$$
  with $\chi_k$ a Dirichlet character with period $k$.

and asks:

  Does this product over $n$ converge for non-principal characters in the domain
  $\Re(s)>\frac12$ (numerical evidence suggests it does), or is this just as problematic to
  prove as it is for the product over primes?

Reading choices:
* The product runs over ALL integers n >= 2 (as the post writes it), not over primes.
* A Dirichlet character with period k is a `DirichletCharacter ℂ k` with `k ≠ 0`; it is
  evaluated at the natural number n through the cast to `ZMod k`. Non-principal means
  `χ ≠ 1`. Every modulus k >= 1 and every non-principal character are covered.
* s is any complex number with real part greater than 1/2; n^s is `Complex.cpow`, so
  the factor is `(1 - χ n * n ^ (-s))⁻¹`.
* Converge means the usual notion for infinite products: the truncated products
  `∏ n ∈ Finset.Icc 2 M` (in the order of n) have a limit as M tends to infinity, and this
  limit is nonzero. (Each factor is defined and nonzero, since the norm of `χ n * n ^ (-s)`
  is at most n^(-1/2) < 1.)
* The answer is YES, so the claim is stated positively. The side question about the
  product over primes and the request for references are not stated.

Disclosure: the only answer in the dump (answer 209860, score 1, not accepted) gives
Pari truncated products for chi_4 at s = 0.50001 that keep growing and suggests that there is no
numerical support; this does not settle the question (the growth is a large but finite factor
coming from the sum of chi(n)^2/(2 n^(2s))). The dump ends April 2024; later answers were not
available.

Numeric check (numpy, truncated products up to M = 10^7): chi_4 at s = 0.6 gives
1.763, 1.900, 1.990, 2.049 for M = 10^4..10^7 (consistent with a limit near 2.15 after the
predicted tail correction); chi_4 at s = 0.55+3i stays near 1.88+0.12i; the complex character
mod 5 with chi(2) = i at s = 0.6+2i gives 1.6679+1.6912i stably.
-/

namespace OMA.S_mo_209832

open Filter Topology

/-- For every non-principal Dirichlet character χ (any modulus k ≥ 1) and every complex s with
Re s > 1/2, the truncated products of `∏_{n ≥ 2} (1 - χ(n) n^(-s))⁻¹` converge to a nonzero
limit. -/
theorem main :
    ∀ (k : ℕ) [NeZero k] (χ : DirichletCharacter ℂ k), χ ≠ 1 →
      ∀ s : ℂ, 1 / 2 < s.re →
        ∃ L : ℂ, L ≠ 0 ∧
          Tendsto (fun M : ℕ => ∏ n ∈ Finset.Icc 2 M, (1 - χ (n : ZMod k) * (n : ℂ) ^ (-s))⁻¹)
            atTop (𝓝 L) := by
  sorry

end OMA.S_mo_209832
