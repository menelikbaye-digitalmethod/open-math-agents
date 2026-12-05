import Mathlib

/-!
# A character sum $\sum_{0<n\leq Y}\chi_4(n)\chi_0^{(k)}(n)$ estimate

Source: https://mathoverflow.net/questions/326444
Credit: @xor2k

The question (MathOverflow 326444) reads, in the part that poses the claim:
  I'm reading the paper 'Jutila, Matti. 'On the Mean Value of $L (1/2, χ)$ FW Real Characters.'
  Analysis 1.2 (1981): 149-161.'
  Let $\chi_4(n)$ be the real primitive nonprincipal character of modulo 4, that is,
  $$\chi_4(n)=\begin{cases} 1, & n \equiv 1 \quad(4) \\ -1, & n \equiv 3 \quad(4) \\
    0, & \text{otherwise} \end{cases}$$,
  and $\chi_0^{(k)}$ be a principal character mod $k$. We denote the function that gives the
  number of positive divisor and the mobius function by $\tau(n)$ and $\mu(n)$ respectively.
  In the paper p.152, the author estimates a character sum (stated below) as the following:
  $$\frac{1}{2}\sum_{a\leq X^{1/2}}\mu(a)\chi_0^{(2k)}(a)
    \sum_{0<n\leq Xa^{-2}}(\chi_0^{(2)}(n)+\chi_4(n))\chi_0^{(k)}(n)$$
  $$=\frac{1}{2}X(\phi(2k)/2k)\sum_{a\leq X^{1/2}}\mu(a)\chi_0^{(2k)}(a)a^{-2}
    +O(X^{1/2}\tau(k)).$$
  [...] However I cannot derive this equation. The author says that he used the 'elementary
  estimates for character sums', but if I use the 'elementary estimates', for example,
  $\sum \chi(n) \leq q$ or the Polya-Vinogradov inequality
  $\sum \chi(n) \ll q^{1/2}\log q$ (here $q$ is the modulus of character $\chi$), it is not
  really effective in my view. [...] How I derive the estimate in the paper?

What is stated: the quoted estimate itself, which the asker cannot derive and asks to have
derived (the asker believes that the Polya-Vinogradov route cannot give the factor `τ(k)`). The
asker's intermediate guesses (which part of the sum produces which part of the error term) are
not stated. The estimate is taken as the post quotes it; the paper itself was not consulted.

Reading choices:
* The O-term is read as uniform in both parameters: there is one real constant `C` such that for
  every real `X ≥ 1` and every integer `k ≥ 1` the absolute value of the difference of the two
  sides is at most `C * X^{1/2} * τ(k)`. (The factor `τ(k)` in the error term only makes sense
  for a bound that is uniform in `k`; for a fixed `k` it would be a constant. The post gives no
  range for `X`; in the paper `X` is a large real parameter. For `0 ≤ X < 1` both sides are
  empty sums, so the lower limit `1` loses nothing.)
* `X` is a real number; `a` runs over the positive integers with `a ≤ X^{1/2}`, that is over
  `Finset.Icc 1 ⌊√X⌋₊`; `n` runs over the integers with `0 < n ≤ X a^{-2}`, that is over
  `Finset.Icc 1 ⌊X / a^2⌋₊`.
* `χ_0^{(m)}` is the principal character modulo `m`: `chi0 m n = 1` if `gcd(n, m) = 1`, and `0`
  otherwise. It is used with `m = 2`, `m = k` and `m = 2k`.
* `χ_4` is defined by the three cases of the post (`chi4`).
* `μ` is `ArithmeticFunction.moebius`, `φ` is `Nat.totient`, and `τ(k)` is the number of positive
  divisors of `k`, `(Nat.divisors k).card`. `φ(2k)/2k` is the real quotient `φ(2k) / (2k)`.

The page had no answers in the public data dump of April 2024 (later answers and edits were not
seen).
-/

namespace OMA.S_mo_326444

/-- The principal character modulo `m`: `1` if `gcd(n, m) = 1`, and `0` otherwise. -/
noncomputable def chi0 (m n : ℕ) : ℝ :=
  if Nat.Coprime n m then 1 else 0

/-- The nonprincipal character modulo 4: `1` if `n ≡ 1 (4)`, `-1` if `n ≡ 3 (4)`, `0` otherwise. -/
noncomputable def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- The estimate quoted from Jutila's paper, with an error term uniform in `X ≥ 1` and `k ≥ 1`. -/
theorem main :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ k : ℕ, 1 ≤ k →
      |(1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
            (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a *
              ∑ n ∈ Finset.Icc 1 ⌊X / (a : ℝ) ^ 2⌋₊, (chi0 2 n + chi4 n) * chi0 k n
          - (1 / 2 : ℝ) * X * ((Nat.totient (2 * k) : ℝ) / (2 * (k : ℝ))) *
            ∑ a ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
              (ArithmeticFunction.moebius a : ℝ) * chi0 (2 * k) a / (a : ℝ) ^ 2|
        ≤ C * Real.sqrt X * ((Nat.divisors k).card : ℝ) := by
  sorry

end OMA.S_mo_326444
