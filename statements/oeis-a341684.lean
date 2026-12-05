import Mathlib

/-!
# A341684: the 2-adic integer Sum_{k>=0} k! is transcendental and normal

Source: https://oeis.org/A341684
Credit: @faddat

OEIS name: Expansion of the 2-adic integer Sum_{k>=0} k!.

OEIS comments. For every prime p, since valuation(k!, p) goes to infinity as k increases,
Sum_{k>=0} k! is a well-defined p-adic constant.
Conjecture: this constant is transcendental, which means that it is not the root of any
polynomial with integer coefficients.
Conjecture: this constant is normal, which means for every binary (base-2) string s with
length k, if we denote N(s,n) as the number of occurrences of s in the first n digits,
then lim_{n->inf} N(s,n)/n = 1/2^k.

Both conjectures of the entry are stated, as a conjunction. The polynomial in the first
is nonzero. The digits are those of the 2-adic expansion: digit i (offset 0, as in the
OEIS data 0, 1, 0, 1, 1, 0, ...) is the coefficient of 2^i. An occurrence of s in the
first n digits is a window of k consecutive digits, lying within the first n digits,
equal to s.
-/

namespace OMA.S_oeis_a341684

/-- The 2-adic integer `∑_{k ≥ 0} k!`. -/
noncomputable def c : ℤ_[2] := ∑' k : ℕ, (k.factorial : ℤ_[2])

/-- The `i`-th binary digit of `c` (the coefficient of `2 ^ i`). -/
noncomputable def digit (i : ℕ) : ℕ := (PadicInt.appr c (i + 1)) / 2 ^ i % 2

/-- The number of occurrences of the string `s` of length `k` in the first `n` digits. -/
noncomputable def occurrences (k : ℕ) (s : Fin k → ℕ) (n : ℕ) : ℕ :=
  Set.ncard {i : ℕ | i + k ≤ n ∧ ∀ j : Fin k, digit (i + j) = s j}

/-- Conjectures: `c` is not a root of any nonzero integer polynomial, and `c` is normal
in base 2. -/
theorem main :
    (∀ p : Polynomial ℤ, p ≠ 0 → Polynomial.aeval c p ≠ 0) ∧
    (∀ (k : ℕ) (s : Fin k → ℕ), 0 < k → (∀ j, s j < 2) →
      Filter.Tendsto (fun n : ℕ => (occurrences k s n : ℝ) / (n : ℝ)) Filter.atTop
        (nhds (1 / (2 : ℝ) ^ k))) := by
  sorry

end OMA.S_oeis_a341684
