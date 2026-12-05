import Mathlib

/-!
# arXiv 2404.01508: A Complete Congruence System for the Erdos-Straus Conjecture

Source: https://arxiv.org/abs/2404.01508 (Miguel Angel Lopez)
Credit: @marcusbuffett

The paper's headline conjecture (every prime has a solution of Type A or Type B) is open. This file
states the theorems the paper proves about the structure of Erdos-Straus solutions:

* Theorem 3: if `n` is odd, `n ≥ 5` and `3 ∤ n`, then `n ^ 2 ≡ 1 (mod 24)`.
* Theorem 4: for `p, d ∈ ℕ` (positive), `p` has a Type B solution with parameter `d`, that is
  `4 / p = 1 / (d u v) + 1 / (d u p) + 1 / (d v p)` for some positive `u, v`, if and only if there is
  a positive `n` with `p ≡ -n (mod 4 d n - 1)`. The paper states it for prime `p` and remarks that
  the characterization does not use primality, so it is stated here for every positive `p`. The
  extra claim that the solution is of Type II (which needs Monks and Velingker) is not included.
* Theorem 10: for every `N` there are `N` consecutive natural numbers each of which satisfies the
  Erdos-Straus conjecture.

Reading choices:
* `a` is Egyptian of order 3 (Definition 1) when `4 / a = 1 / x + 1 / y + 1 / z` for positive
  integers `x, y, z`, the equation read in `ℚ`.
* The congruence `p ≡ -n (mod 4 d n - 1)` is read in `ℤ` as `(4 d n - 1) ∣ (p + n)`.
* The consecutive numbers of Theorem 10 are taken positive, since `4 / 0` is meaningless.
-/

namespace OMA.S_arxiv_2404_01508

/-- `a` is Egyptian of order 3: `4 / a` is a sum of three unit fractions with positive
denominators. -/
def EgyptianOrder3 (a : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / a = 1 / x + 1 / y + 1 / z

/-- `a` has a Type B solution with parameter `d`: a solution of the form `(d u v, d u a, d v a)`. -/
def HasTypeBSolution (a d : ℕ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
    (4 : ℚ) / a = 1 / (d * u * v) + 1 / (d * u * a) + 1 / (d * v * a)

/-- Theorems 3, 4 and 10 of arXiv 2404.01508. -/
theorem main :
    (∀ n : ℕ, Odd n → 5 ≤ n → ¬ 3 ∣ n → n ^ 2 ≡ 1 [MOD 24]) ∧
    (∀ p d : ℕ, 0 < p → 0 < d →
      (HasTypeBSolution p d ↔
        ∃ n : ℕ, 0 < n ∧ ((4 * d * n : ℤ) - 1) ∣ ((p : ℤ) + n))) ∧
    (∀ N : ℕ, ∃ m : ℕ, 0 < m ∧ ∀ i < N, EgyptianOrder3 (m + i)) := by
  sorry

end OMA.S_arxiv_2404_01508
