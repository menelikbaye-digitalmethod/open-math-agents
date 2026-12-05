import Mathlib

/-!
# An alternating binomial convolution identity

Source: https://arxiv.org/abs/2010.07521, Lemma 4 (Hurwitz-Hodge integrals paper, "Polynomiality of
Z_2 Hurwitz-Hodge Integrals")

For 0 ≤ k ≤ n, the sum over all pairs (l, m) of naturals with l + m = 2(n - k) of
(-1)^(n-l) C(n,l) C(n,m) equals (-1)^k C(n,k). Binomials C(n,j) vanish for j > n, so the sum
effectively runs over l, m ≤ n. The identity is the coefficient of x^(2(n-k)) in
(x-1)^n (x+1)^n = (x^2-1)^n.

Modelling note: the printed Lemma 4 writes the sign as (-1)^l, which is off by a factor (-1)^n
and is false for odd n (for example n = 1, k = 0 gives -1 on the left and 1 on the right). The
paper's own proof uses the coefficient (-1)^(n-l) of x^l in (x-1)^n, so this statement follows the
proof. It is equivalent to: the printed left side equals (-1)^(n+k) C(n,k). The sum is taken in
the integers with Finset.HasAntidiagonal.antidiagonal.
-/

namespace OMA.S_arxiv_2010_07521

theorem main : ∀ n k : ℕ, k ≤ n →
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * (n - k)),
        (-1 : ℤ) ^ (n - p.1) * (n.choose p.1 : ℤ) * (n.choose p.2 : ℤ) =
      (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
  sorry

end OMA.S_arxiv_2010_07521
