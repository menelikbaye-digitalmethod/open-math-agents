import Mathlib

/-!
# The lowest-degree part of a skew polynomial left ideal

A. Grishkov and D. Logachev, *Systems of affine equations, their L-functions,
t-holonomic sequences, non-commutative determinants*, Lemma 2.3.
https://arxiv.org/abs/2302.13480

The elements of minimum skew degree in a nonzero left ideal are all
left multiples of one element by ordinary polynomials in T. This
element is unique up to a nonzero scalar in the coefficient field.
The twist is represented by a monoid action, which includes the
coefficientwise Frobenius used in the paper.
-/

namespace OMA.S_arxiv_2302_13480

open SkewPolynomial

abbrev Twisted (K : Type*) [Field K] := SkewPolynomial (Polynomial K)

def DegreeLE {K : Type*} [Field K] (P : Twisted K) (d : ℕ) : Prop :=
  ∀ j, d < j → coeff P j = 0

def IsLowestGenerator {K : Type*} [Field K]
    [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (J : Ideal (Twisted K)) (d : ℕ) (P : Twisted K) : Prop :=
  P ∈ J ∧ coeff P d ≠ 0 ∧ DegreeLE P d ∧
  (∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0) ∧
  (∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P)

theorem main : ∀ (K : Type) [Field K]
    [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
    (J : Ideal (Twisted K)), J ≠ ⊥ →
    ∃ d P, IsLowestGenerator J d P ∧
      ∀ e Q, IsLowestGenerator J e Q →
        e = d ∧ ∃ u : Kˣ, Q = SkewPolynomial.C (Polynomial.C (u : K)) * P := by
  sorry

end OMA.S_arxiv_2302_13480
