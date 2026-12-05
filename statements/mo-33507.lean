import Mathlib

/-!
Source: https://mathoverflow.net/questions/33507
Credit: @joaonevess

Now, let $S_{n,d}$ be the set of positive semidefinite forms in $n$ variables
of degree $d$. Let $\Sigma$ be the set of all forms that are a sum of squares
of polynomials.

Question: Can we always choose a countable collection of forms
$Q=\{q_1,q_2\dots\}$ so that for each $p\in S_{n,d}$ we have
$q_i^2p\in\Sigma$ for some $i\in\mathbb N$?

The posted reply cites work on finite families of denominators. An independent
argument settles the countable question in the negative, already for quartics in
five variables. A Baire category argument supplies a point at which every
denominator is nonzero. Four homogeneous linear coordinates vanishing at that
point give a positive semidefinite quartic with leading form
$x^2y^2+y^2z^2+z^2x^2+w^4-4xyzw$. A sum of squares would make this leading
quartic a sum of squares of homogeneous quadratics. Its zeros on three coordinate
axes and at four sign vectors would then force each quadratic to vanish on the
fourth axis, where the quartic is positive.

Forms are homogeneous polynomials with real coefficients in a positive number
$n$ of variables. Positive semidefinite means nonnegative on every real input.
A denominator is a nonzero form and may have any degree. The family is
enumerated by natural numbers, with repetitions permitted, so it can include
finite nonempty families. A sum of squares is a finite sum of squares of real
polynomials in the same variables.
-/

namespace OMA.S_mo_33507

abbrev Forms (n : ℕ) := MvPolynomial (Fin n) ℝ

def IsSumOfSquares {n : ℕ} (p : Forms n) : Prop :=
  ∃ (m : ℕ) (g : Fin m → Forms n), p = ∑ i, g i ^ 2

theorem main :
    ∀ n d : ℕ, 0 < n → ∃ q : ℕ → Forms n,
      (∀ i, q i ≠ 0 ∧ ∃ e : ℕ, (q i).IsHomogeneous e) ∧
      ∀ p : Forms n, p.IsHomogeneous d → (∀ x : Fin n → ℝ, 0 ≤ MvPolynomial.eval x p) →
        ∃ i, IsSumOfSquares (q i ^ 2 * p) := by
  sorry

end OMA.S_mo_33507

