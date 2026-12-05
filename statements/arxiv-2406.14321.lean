import Mathlib

/-!
# The refined hockey stick identity for Gaussian binomials, and its companions

Source: https://arxiv.org/abs/2406.14321, Proposition 4.4, Corollary 4.5, Lemma 4.6 and
Corollary 4.7 (Michele Graffeo, Sergej Monavari, Riccardo Moschetti and Andrea T. Ricolfi,
"The motive of the Hilbert scheme of points in all dimensions")

Section 4 of the paper collects identities between the motivic classes [Gr(i, n)] of
Grassmannians, which are the Gaussian binomial coefficients in the Lefschetz motive L, and
their specialisations at L = 1 to ordinary binomial coefficients. All four are stated here.

* Proposition 4.4 (refined hockey stick identity): for natural numbers alpha, gamma, g with
  gamma ≤ g, the class [Gr(g + 1, g + 1 + alpha)] equals the sum over 0 ≤ k ≤ alpha of
  [Gr(gamma, gamma + alpha - k)] [Gr(g - gamma, g - gamma + k)] L ^ (k (gamma + 1)).
* Corollary 4.5: under the same hypotheses, C(g + 1 + alpha, g + 1) is the sum over
  0 ≤ k ≤ alpha of C(g - gamma + k, g - gamma) C(gamma + alpha - k, gamma).
* Lemma 4.6: for d, k ≥ 1, the sum over 0 ≤ j ≤ k of
  (-1) ^ j [Gr(j, j + d - 1)] [Gr(k - j, d)] L ^ (C(j, 2) - j (k - 1)) vanishes.
* Corollary 4.7: for d ≥ k ≥ 1, the sum over 0 ≤ j ≤ k of
  (-1) ^ j C(j + d - 1, j) C(d, k - j) vanishes.

Modelling notes. The identities only involve the classes [Gr(i, n)] and L, so they are stated
as identities of polynomials in one variable `X` (standing for L) with integer coefficients;
they then hold in any commutative ring, in particular in the Grothendieck ring of varieties.
The class [Gr(i, n)] is the Gaussian binomial coefficient, which the paper writes as a quotient
of L-factorials; here it is defined by the equivalent recursion of the paper's Lemma 4.1 (the
motivic Tartaglia identity), with the paper's convention [Gr(i, n)] = 0 for i > n. The exponent
of L in Lemma 4.6 can be negative, so that identity is stated in the ring of integer Laurent
polynomials. The paper's main theorems on motives of Hilbert schemes are not what is stated.
-/

namespace OMA.S_arxiv_2406_14321

/-- The class `[Gr(i, n)]` of the Grassmannian of `i`-planes in an `n`-dimensional space, as a
polynomial in `X` (the Lefschetz motive): the Gaussian binomial coefficient, defined by
`[Gr(0, n)] = 1`, `[Gr(i + 1, 0)] = 0` and
`[Gr(i + 1, n + 1)] = [Gr(i, n)] + X ^ (i + 1) * [Gr(i + 1, n)]`. -/
noncomputable def gr : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | i + 1, n + 1 => gr i n + Polynomial.X ^ (i + 1) * gr (i + 1) n

theorem main :
    (∀ α γ g : ℕ, γ ≤ g →
      gr (g + 1) (g + 1 + α) =
        ∑ k ∈ Finset.range (α + 1),
          gr γ (γ + α - k) * gr (g - γ) (g - γ + k) * Polynomial.X ^ (k * (γ + 1))) ∧
    (∀ α γ g : ℕ, γ ≤ g →
      (g + 1 + α).choose (g + 1) =
        ∑ k ∈ Finset.range (α + 1), (g - γ + k).choose (g - γ) * (γ + α - k).choose γ) ∧
    (∀ d k : ℕ, 1 ≤ d → 1 ≤ k →
      ∑ j ∈ Finset.range (k + 1),
        (-1 : LaurentPolynomial ℤ) ^ j * Polynomial.toLaurent (gr j (j + d - 1)) *
          Polynomial.toLaurent (gr (k - j) d) *
          LaurentPolynomial.T (((j.choose 2 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) - 1)) = 0) ∧
    (∀ d k : ℕ, 1 ≤ k → k ≤ d →
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j * ((j + d - 1).choose j : ℤ) * (d.choose (k - j) : ℤ) = 0) := by
  sorry

end OMA.S_arxiv_2406_14321
