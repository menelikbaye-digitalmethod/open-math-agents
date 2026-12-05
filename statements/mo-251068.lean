import Mathlib

/-!
# A partition expansion of the Euler and Nekrasov–Okounkov product

Source: https://mathoverflow.net/questions/251068
Credit: @harryxo

The question asks for a combinatorial expansion of
$\prod_{j\geq 0}(1-tx^j)^{z-1}$ with $t$, $x$, and $z$ all formal.
The coefficient of $t^n x^d$ is a sum over partitions of $d$ into $n$ parts,
allowing zero parts. A part size with multiplicity $k$ contributes
$(-1)^k\binom{z-1}{k}$.

Formalization notes:
* The coefficient ring is $\mathbb Q[z]$. The two indices of a multivariate
  monomial record the degrees in $t$ and $x$.
* For a coefficient with degrees $n,d$, the original product only uses factors
  $j \le d$ and binomial terms $k \le n$. Every other nonconstant monomial has
  degree too high in $x$ or $t$ to contribute.
* The factors on the left are expanded as truncated generalized binomial series.
  On the right, a partition is recorded by its multiplicities, with their total
  equal to $n$ and their size-weighted total equal to $d$. Size zero is included
  because the original product starts at $j=0$.
-/

namespace OMA.S_mo_251068

open scoped BigOperators

/-- Exponents of the two variables in the formal product. -/
noncomputable def degree (n d : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![n, d]

/-- The coefficient $(-1)^k\binom{z-1}{k}$ as a polynomial in $z$. -/
noncomputable def weight (k : ℕ) : Polynomial ℚ :=
  Polynomial.C ((-1 : ℚ) ^ k / k.factorial) *
    ∏ s ∈ Finset.range k, (Polynomial.X - Polynomial.C (s + 1 : ℚ))

/-- The terms up to degree $n$ in $t$ of the factor at index $j$. -/
noncomputable def factor (n j : ℕ) : MvPolynomial (Fin 2) (Polynomial ℚ) :=
  ∑ k : Fin (n + 1), MvPolynomial.monomial (degree k (j * k)) (weight k)

theorem main : ∀ n d : ℕ,
    MvPolynomial.coeff (degree n d) (∏ j : Fin (d + 1), factor n j) =
      ∑ multiplicity ∈ (Finset.univ : Finset (Fin (d + 1) → Fin (n + 1))).filter
        (fun m => (∑ j : Fin (d + 1), (m j : ℕ)) = n ∧
          (∑ j : Fin (d + 1), (j : ℕ) * (m j : ℕ)) = d),
        ∏ j, weight (multiplicity j) := by
  sorry

end OMA.S_mo_251068
