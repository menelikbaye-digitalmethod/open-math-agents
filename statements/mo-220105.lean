import Mathlib

/-!
# The mean prime factor: the post's example and its three stated properties

Title of the post: 'Behavior of the "mean prime factor" of numbers'.

Source: https://mathoverflow.net/questions/220105

The posing sentences, quoted from the post (TeX as posted):

'Define $f(n)$ to be the floor of the geometric mean of all the prime factors of $n$. For example,
$$n = 6500 = 2^2 \cdot 5^3 \cdot 13 = 2 \cdot 2 \cdot 5 \cdot 5 \cdot 5 \cdot 13 \;.$$
$$f(6500) = \lfloor\left( 2 \cdot 2 \cdot 5 \cdot 5 \cdot 5 \cdot 13 \right)^{\frac{1}{6}}\rfloor = \lfloor 4.32 \rfloor = 4 \;. $$
For $n$ a prime, $f(n) = n$, i.e., the primes are fixed points of $f(\;)$. For $n$ a prime power $p^k$,
$f(n)=p$ (as Julian Rosen observed). Greg Martin noted that $$ f(n) = \lfloor n ^ {1/\Omega(n)} \rfloor $$ where
$\Omega(n)$ is the number of primes dividing $n$ counted with multiplicity.'

Reading choices.
* 'all the prime factors of n' are counted with multiplicity, as the example shows: the list
  `n.primeFactorsList` (for 6500 it is 2, 2, 5, 5, 5, 13). `meanPrimeFactor n` is the floor (`Nat.floor`) of the
  real geometric mean of that list.
* The four claims of the quoted passage are stated: f(6500) = 4; f(p) = p for primes p; f(p^k) = p for primes p
  and k ≥ 1; and f(n) = ⌊n^(1/Ω(n))⌋ for n ≥ 2, with Ω = `ArithmeticFunction.cardFactors`. (For n = 1 there are no
  prime factors and the post does not use f(1).)
* The post's question (an explanation of the shape of the graphs of |f⁻¹(k)| up to 10^7) is not a precise claim
  and is not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_220105

/-- The post's `f`: the floor of the geometric mean of the prime factors of `n`, counted with multiplicity. -/
noncomputable def meanPrimeFactor (n : ℕ) : ℕ :=
  ⌊((n.primeFactorsList.prod : ℕ) : ℝ) ^ ((1 : ℝ) / n.primeFactorsList.length)⌋₊

theorem main :
    meanPrimeFactor 6500 = 4 ∧
    (∀ p : ℕ, p.Prime → meanPrimeFactor p = p) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → meanPrimeFactor (p ^ k) = p) ∧
    (∀ n : ℕ, 2 ≤ n →
      meanPrimeFactor n = ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊) := by
  sorry

end OMA.S_mo_220105
