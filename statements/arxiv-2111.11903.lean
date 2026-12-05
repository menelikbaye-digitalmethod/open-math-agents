import Mathlib

/-!
# Coefficients of even powers of the Catalan generating function (Lemma LT1, eq. (lt1a), arXiv 2111.11903)

Source: https://arxiv.org/abs/2111.11903 (Svante Janson, Baptiste Louf, Unicellular maps vs hyperbolic
surfaces in large genus: simple closed curves, Section "Counting paths in trees", Lemma LT1, equation (lt1a))

> B(z) := (1 − sqrt(1 − 4z)) / (2z) = sum_{n ≥ 0} Cat_n z^n,
> where Cat_n := binom(2n, n) / (n + 1) is the n-th Catalan number. [...]
> Lemma. Let t be a rooted plane tree of size l. Then the number of rooted plane trees of size n with a
> marked rooted subtree isomorphic to t is
>   T_{n,l} = 2n [z^{n−l}] B(z)^{2l} = 2l binom(2n, n − l),   n ≥ l.

What is stated: the second equality of (lt1a), i.e. the generating function identity
2n [z^{n−l}] B(z)^{2l} = 2l binom(2n, n − l) for all n ≥ l ≥ 0, which the paper derives from the
Lagrange--Bürmann formula. The first equality (the bijective count of trees with a marked subtree) and
the asymptotic statement of the lemma are not stated here.

Conventions: B(z) is Mathlib's `PowerSeries.catalanSeries : PowerSeries ℕ`, the power series
sum_n (catalan n) z^n with `catalan n` the n-th Catalan number; [z^k] is `PowerSeries.coeff k`;
binom is `Nat.choose`. Both sides are natural numbers and the identity is stated in ℕ. The case l = 0
(not in the paper, where l ≥ 1) is included and reads 2n [z^n] 1 = 0.
-/

namespace OMA.S_arxiv_2111_11903

theorem main : ∀ n l : ℕ, l ≤ n →
    2 * n * PowerSeries.coeff (n - l) (PowerSeries.catalanSeries ^ (2 * l))
      = 2 * l * (2 * n).choose (n - l) := by
  sorry

end OMA.S_arxiv_2111_11903
