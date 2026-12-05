import Mathlib

/-!
# Proof of Hales-Jewett Theorem (Bergelson-Leibman, Proposition L (vdW), case q = 1)

Source: https://mathoverflow.net/questions/309928
Credit: @xor2k

The question quotes Proposition L (vdW) from the paper 'Set-polynomials and polynomial
extension of the Hales-Jewett Theorem' by Bergelson and Leibman:

'Proposition L.(vdW) Let (X,rho) be a compact metric space. q in N. Let T be a continuous
self-mapping of X. Let A be a set consisting of q pairwise distinct natural numbers
A={p_i in N: i=1,...q}; assume without loss of generality that p_1<...<p_q.
Then for any epsilon>0 there exists N in Z_{>=0}, such that for any x in X there exists
n<=N, n!=0, and a<=p_q(N-n) such that for any p in A, rho(T^{a+pn}x,T^ax)<epsilon.'

and asks: 'So, my problem is to prove the stated proposition when q=|A|=1.'

Reading choices:
* Only the case q = 1 is stated (that is what is asked): A = {p}, so p_q = p and the
  condition 'for any p in A' is the single inequality for p.
* X is a compact metric space (Mathlib MetricSpace plus CompactSpace), rho is dist.
* T is continuous, as in the post. The hypothesis is kept although the proof does not use it.
* N, n, a are natural numbers (N in Z_{>=0}; a is an exponent of T, so a >= 0);
  the ranges are exactly 1 <= n <= N (n <= N, n != 0) and a <= p * (N - n), where N - n is
  an honest difference since n <= N. The quantifier order is the post's:
  for all epsilon, exists N, for all x, exists n and a.
* p ranges over all natural numbers, including 0. This covers both conventions for N
  (with or without 0); for p = 0 the claim is trivial. So the statement is not weaker than
  the one with p >= 1.
* T^k is the k-th iterate T^[k].
Numeric check (before proving): rotation by sqrt 2, the doubling map and a perturbed tripling
map on R/Z, p in {1,3,5}, epsilon = 0.05, N = 40, 2000 random x each: no failures.
The dump of the page (until April 2024) has no answers; answers posted later were not
available. So no answer on the page settles the question.
-/

namespace OMA.S_mo_309928

universe u

theorem main :
    ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      ∀ (p : ℕ) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ x : X, ∃ n a : ℕ, n ≤ N ∧ n ≠ 0 ∧ a ≤ p * (N - n) ∧
          dist (T^[a + p * n] x) (T^[a] x) < ε := by
  sorry

end OMA.S_mo_309928
