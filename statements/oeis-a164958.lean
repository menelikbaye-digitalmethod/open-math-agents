import Mathlib

/-!
# A164958: Shevelev's conjecture on non-Labos k-primes with the interval property

Source: https://oeis.org/A164958
Credit: @rantech-za

Comment of Vladimir Shevelev (Sep 02 2009) in A164958: for real `k > 1`, a Labos `k`-prime is
the number `a_k(n)` (`n ≥ 1`) that is the smallest number such that `pi(a_k(n)) - pi(a_k(n)/k) = n`.
If `p` is a Labos `k`-prime such that `p/k` lies in the open interval `(p_m, p_(m+1))` between two
consecutive primes with `p_m ≥ 3`, then the interval `(k*p_m, p)` contains a prime.
Conjecture: for every `k > 1` there exist primes that are not Labos `k`-primes and that possess
this property. For example, for `k = 2` the smallest such prime is 131.

Conventions and readings.
* `pi(x)` for real `x ≥ 0` is the number of primes `≤ x`, i.e. `Nat.primeCounting ⌊x⌋₊`, and the
  smallest number is taken over the natural numbers, as in A080359 (the case `k = 2`).
* The property is read as a conjunction: `p/k` does lie strictly between consecutive primes
  `p_m < p_(m+1)` with `p_m ≥ 3`, and a prime lies strictly between `k*p_m` and `p`. The vacuous
  reading (an implication) would make the prime 5 (with `5/2 < 3`) a non-Labos 2-prime with the
  property, contradicting the quoted smallest example 131; with the conjunctive reading a Python
  check (and a computable Lean mirror of these definitions with rational `k`) gives exactly 131 as
  the smallest example for `k = 2` (then 151, 229, 233, 311, 571), reproduces the Labos 2-primes
  of A080359, and confirms Shevelev's theorem (each Labos `k`-prime below 600 to which the
  hypothesis applies has the property) for `k = 2, 3`.
* The conjecture is stated as existence of at least one such prime for each real `k > 1`.
* Consecutive primes are `Nat.nth Nat.Prime m` and `Nat.nth Nat.Prime (m + 1)` (0-indexed).

Note: the DATA of A164958 (from its Mathematica program) lists the Labos 3-primes and omits primes
such as 227 that have the property without being Labos 3-primes; the conjecture does not depend on
that data.
-/

namespace OMA.S_oeis_a164958

/-- `pi(y) - pi(y/k)`: the number of primes in `(y/k, y]`. -/
noncomputable def labosCount (k : ℝ) (y : ℕ) : ℕ :=
  Nat.primeCounting y - Nat.primeCounting ⌊(y : ℝ) / k⌋₊

/-- `p` is a Labos `k`-prime: for some `n ≥ 1`, `p` is the smallest natural number `y` with
`pi(y) - pi(y/k) = n`. -/
def IsLabosPrime (k : ℝ) (p : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ labosCount k p = n ∧ ∀ y : ℕ, y < p → labosCount k y ≠ n

/-- The interval property: `p/k ∈ (p_m, p_(m+1))` for consecutive primes with `p_m ≥ 3`, and the
interval `(k*p_m, p)` contains a prime. -/
def HasIntervalProperty (k : ℝ) (p : ℕ) : Prop :=
  ∃ m : ℕ, 3 ≤ Nat.nth Nat.Prime m ∧
    ((Nat.nth Nat.Prime m : ℕ) : ℝ) < (p : ℝ) / k ∧
    (p : ℝ) / k < ((Nat.nth Nat.Prime (m + 1) : ℕ) : ℝ) ∧
    ∃ q : ℕ, q.Prime ∧ k * ((Nat.nth Nat.Prime m : ℕ) : ℝ) < (q : ℝ) ∧ q < p

theorem main : ∀ k : ℝ, 1 < k →
    ∃ p : ℕ, p.Prime ∧ ¬ IsLabosPrime k p ∧ HasIntervalProperty k p := by
  sorry

end OMA.S_oeis_a164958
