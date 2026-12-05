import Mathlib

/-!
# OEIS A384669: records of the sum of powers of the prime exponents

Source: https://oeis.org/A384669
Credit: Sudharsan Rajendiran

A384669 lists the positive integers setting a new record for the sum of the square roots of the
prime exponents. It is the case `x = 1/2` of a family `A_x`: for `k = ∏ p_i ^ e_i` put
`f_x(k) = ∑ e_i ^ x`, and let `A_x` be the set of `k ≥ 1` at which `f_x(k)` sets a new record
(strictly larger than `f_x(j)` for all `1 ≤ j < k`). The entry (Hal M. Switkay, Jun 2025) lists
the following conjectures, all stated here as one conjunction:
1. for `0 ≤ x < y ≤ 1` the ranges of `A_x` and `A_y` have finite intersection;
2. `A_0+` (the limit of `A_x` as `x → 0⁺`) coincides with A168264, and `A_1-` (the limit as
   `x → 1⁻`) coincides with A029744 without the term 3;
3. for `0 < x < 1` and every natural number `d ≥ 1`, `d` divides some term of `A_x`, infinitely
   many terms of `A_x`, and all sufficiently large terms of `A_x`;
4. with `S_n` the set of real `x` at which `A_x(n)` attains its minimum over all real `x`, for
   every `n ≥ 10` the set `S_n` lies in `[log 2 / log 3, log 3 / log 4]`.

Conventions: `A_x(n)` (offset 1) is `Nat.nth (· ∈ A x) (n - 1)` (every `A_x` is infinite, a fact
recorded in the entry). Since the terms are integers, the limit of `A_x` as `x → 0⁺` (resp.
`x → 1⁻`) is read termwise: for each `n`, `A_x(n)` is eventually equal to the `n`-th term of the
limit sequence. A168264 is the set of `n ≥ 1` such that for all sufficiently large `k`,
`d(n^k) > d(m^k)` for all `1 ≤ m < n`; A029744 is the set of numbers `2^k` or `3 * 2^k`.
`x ^ y` for reals is `Real.rpow`, so `e ^ 0 = 1`.
-/

namespace OMA.S_oeis_a384669

/-- `f_x(k) = ∑ e_i ^ x` over the prime factorization `k = ∏ p_i ^ e_i` (zero for `k = 1`). -/
noncomputable def f (x : ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ k.primeFactors, ((k.factorization p : ℕ) : ℝ) ^ x

/-- `A_x`: the positive integers `k` at which `f_x` sets a new record. -/
def A (x : ℝ) : Set ℕ :=
  {k | 0 < k ∧ ∀ j : ℕ, 0 < j → j < k → f x j < f x k}

/-- `A_x(n)`, the `n`-th term (offset 1) of `A_x`. -/
noncomputable def term (x : ℝ) (n : ℕ) : ℕ :=
  Nat.nth (· ∈ A x) (n - 1)

/-- A384669 itself is `A_(1/2)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  term (1 / 2) n

/-- A168264: `n ≥ 1` with `d(n^k) > d(m^k)` for all `1 ≤ m < n`, for all sufficiently large `k`. -/
def B168264 : Set ℕ :=
  {n | 0 < n ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ, 0 < m → m < n →
    (m ^ k).divisors.card < (n ^ k).divisors.card}

/-- A029744 without the term 3: numbers of the form `2^k` or `3 * 2^k`, other than 3. -/
def B029744' : Set ℕ :=
  {n | n ≠ 3 ∧ ∃ k : ℕ, n = 2 ^ k ∨ n = 3 * 2 ^ k}

/-- `S_n`: the set of real `x` at which `A_x(n)` attains its minimum over all real `x`. -/
def S (n : ℕ) : Set ℝ :=
  {x | ∀ y : ℝ, term x n ≤ term y n}

theorem main :
    (∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → (A x ∩ A y).Finite) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), term x n = Nat.nth (· ∈ B168264) (n - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1), term x n = Nat.nth (· ∈ B029744') (n - 1)) ∧
    (∀ x : ℝ, 0 < x → x < 1 → ∀ d : ℕ, 1 ≤ d →
      (∃ k ∈ A x, d ∣ k) ∧
      {k | k ∈ A x ∧ d ∣ k}.Infinite ∧
      (∃ N : ℕ, ∀ k ∈ A x, N ≤ k → d ∣ k)) ∧
    (∀ n : ℕ, 10 ≤ n →
      S n ⊆ Set.Icc (Real.log 2 / Real.log 3) (Real.log 3 / Real.log 4)) := by
  sorry

end OMA.S_oeis_a384669
