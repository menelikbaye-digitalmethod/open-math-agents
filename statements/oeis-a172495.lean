import Mathlib

/-!
# A172495: a(n) = numerator of fraction whose decimal representation is (n).(1)(2)(3)...(n-1)(n).

Source: https://oeis.org/A172495
Credit: @kristianstoyl

The entry lists the sequence of denominators of the same fractions (10, 25, 1000, 5000, 20000,
15625, 10000000, ...) and two opposite conjectures about it:
* Conjecture: this sequence is not equal to the sequence A078257. (original comment in the entry)
* I conjecture that it is the same as A078257. (Franklin T. Adams-Watters, Mar 29 2014)

A078257 (https://oeis.org/A078257): a(n) = denominator(N) where N = 0.123...n (concatenation of
1 to n after the decimal point).

The two conjectures contradict each other, so they cannot be stated as a conjunction. `main` states
the second one (the sequences are the same, term by term, for all n >= 1). The first one is exactly
its negation: a proof of `main` refutes the first conjecture and a disproof of `main` proves it.
(A later comment in the entry, by Michael S. Branicky, says that the denominators are the same.)

Conventions:
- `concat n` is the natural number whose decimal representation is the concatenation
  (1)(2)(3)...(n-1)(n) of the decimal representations of 1, ..., n (for example
  `concat 11 = 1234567891011`).
- `frac n` is the rational number 0.(1)(2)...(n), that is `concat n / 10 ^ E` where `E` is the
  number of decimal digits of `concat n`.
- `x n = n + frac n` is the rational number with decimal representation (n).(1)(2)...(n-1)(n);
  A172495(n) is its numerator `a n` and `den n` is its denominator (both in lowest terms).
- Offset 1 for both sequences; the statement is for n >= 1.

Data check: evaluated in Lean, `a n` reproduces all 17 listed terms of A172495 (n = 1..17),
`den n` reproduces the 10 denominators listed in the comment, and `A078257 n` reproduces all 19
listed terms of A078257 (n = 1..19).
-/

namespace OMA.S_oeis_a172495

/-- The number whose decimal representation is the concatenation of 1, 2, ..., n. -/
def concat : ℕ → ℕ
  | 0 => 0
  | n + 1 => concat n * 10 ^ (Nat.digits 10 (n + 1)).length + (n + 1)

/-- The rational number 0.(1)(2)(3)...(n): the concatenation of 1 to n after the decimal point. -/
def frac (n : ℕ) : ℚ :=
  (concat n : ℚ) / 10 ^ (Nat.digits 10 (concat n)).length

/-- The rational number whose decimal representation is (n).(1)(2)(3)...(n-1)(n). -/
def x (n : ℕ) : ℚ :=
  (n : ℚ) + frac n

/-- A172495(n): the numerator of the fraction (n).(1)(2)(3)...(n-1)(n). -/
def a (n : ℕ) : ℤ :=
  (x n).num

/-- The sequence of denominators of the same fractions (given in the comment of A172495). -/
def den (n : ℕ) : ℕ :=
  (x n).den

/-- A078257(n): the denominator of 0.123...n. -/
def A078257 (n : ℕ) : ℕ :=
  (frac n).den

theorem main : ∀ n : ℕ, 1 ≤ n → den n = A078257 n := by
  sorry

end OMA.S_oeis_a172495
