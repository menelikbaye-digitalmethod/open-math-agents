import Mathlib

/-!
# Invertibility of random Vandermonde matrix

Source: https://mathoverflow.net/questions/178058
Credit: @xor2k

The question (MathOverflow 178058) reads, in plain text:
  Let kappa, d in N and f is a uniform probability measure on D = [-1,1]^kappa. In addition, let
  p = p(kappa,d) := binomial(kappa + d, kappa) and define I_{kappa,d} = {(j_1,...,j_kappa) :
  0 <= j_1+...+j_kappa <= d} as the set of indices of all monomials of degree at most d (Notice
  that |I_{kappa,d}| = p). Suppose that {s_i}_{i=1}^p = {(s_i(1),...,s_i(kappa)) in D : i = 1,...,p}
  are drawn independently by f. Is it true to say that the multi-variate Vandermonde matrix which
  is given by V_{d,kappa}(s_1,...,s_p) = (s_l^I)^{I in I_{kappa,d}}_{l=1,...,p}
  = (s_l(1)^{j_1} ... s_l(kappa)^{j_kappa})^{I in I_{kappa,d}}_{l=1,...,p} is non-singular almost
  surely.

What is stated: the positive claim as asked, for all natural numbers kappa and d: almost surely
with respect to the law of p independent uniform points of [-1,1]^kappa, the p x p matrix
V_{d,kappa}(s_1,...,s_p) has a two-sided inverse.

Reading choices:
* kappa and d range over all natural numbers including 0 (the claim is also true, trivially, in
  the degenerate cases; this only makes the statement stronger).
* The index set I_{kappa,d} is the finite set of all j in N^kappa (N including 0, exponents of
  monomials) with j_1 + ... + j_kappa <= d; it is written as a filter of the box {0,...,d}^kappa,
  which contains every such j. The columns of V are indexed by the elements of this set, the rows
  by l in Fin p (the points s_1, ..., s_p, counted from 0), with p = Nat.choose (kappa + d) kappa.
  The entry in row l and column j is the product over i of s_l(i)^(j_i), with 0^0 = 1.
* Non-singular: there is a matrix N with V N = 1 and N V = 1 (the row and column index sets are
  different types of the same size p, so this is the honest form of invertibility).
* f is the uniform probability measure on D: Lebesgue measure on R^kappa conditioned on the cube
  D = [-1,1]^kappa (ProbabilityTheory.cond). Drawing the p points independently by f means the
  product measure Measure.pi of p copies of f; almost surely is the corresponding ae filter.

Numeric check: for kappa <= 3, d <= 4, 200 random samples each gave nonzero determinants (and
the count |I_{kappa,d}| = p was confirmed).

Disclosure: the source is an offline dump of the page that ends April 2024. Answer 178059 there
(author not recorded in the dump; score 2, not accepted) answers yes and sketches the route used: the determinant is
a nonzero polynomial and the zero set of a nonzero polynomial has measure zero. Later answers were
not available.
-/

namespace OMA.S_mo_178058

open MeasureTheory

/-- `p = binomial(kappa + d, kappa)`, the number of points. -/
def p (κ d : ℕ) : ℕ := Nat.choose (κ + d) κ

/-- The exponents `j` of all monomials in `kappa` variables of degree at most `d`. -/
def idx (κ d : ℕ) : Finset (Fin κ → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (d + 1)).filter fun j => ∑ i, j i ≤ d

/-- The multivariate Vandermonde matrix: row `l` is the point `s l`, column `j` the monomial
`x ^ j`. -/
def vandermonde (κ d : ℕ) (s : Fin (p κ d) → Fin κ → ℝ) : Matrix (Fin (p κ d)) (idx κ d) ℝ :=
  Matrix.of fun l j => ∏ i, s l i ^ (j : Fin κ → ℕ) i

/-- The cube `D = [-1,1]^kappa`. -/
def cube (κ : ℕ) : Set (Fin κ → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1

/-- The uniform probability measure `f` on the cube. -/
noncomputable def unif (κ : ℕ) : Measure (Fin κ → ℝ) := ProbabilityTheory.cond volume (cube κ)

/-- Almost surely, `p` independent uniform points of `[-1,1]^kappa` give an invertible
multivariate Vandermonde matrix. -/
theorem main : ∀ κ d : ℕ, ∀ᵐ s ∂(Measure.pi fun _ : Fin (p κ d) => unif κ),
    ∃ N : Matrix (idx κ d) (Fin (p κ d)) ℝ,
      vandermonde κ d s * N = 1 ∧ N * vandermonde κ d s = 1 := by
  sorry

end OMA.S_mo_178058
