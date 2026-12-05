import Mathlib

/-!
# A306828: Carmichael numbers whose index is a power of 2 (see A174590).

Source: https://oeis.org/A306828
Credit: @sobrien032

Thomas Ordowski's 2019 sequence (OEIS revision #16, offset 1,1) lists the Carmichael
numbers `m` for which the index `(m - 1) / λ(m)` is `2^k` for some
nonnegative integer `k`. Here `λ(m)` (A002322) is the exponent of the group of
units modulo `m`. A Carmichael number (A002997) is a composite `m` for which
`λ(m)` divides `m - 1`, so the index is an exact integer quotient (A174590).
The first listed term is `a(1) = 7816642561`.

The conjecture in the comment reads
"By Lehmer's totient conjecture, there are no composite numbers m such that
Od(phi(m)) = Od(m-1), where phi(m) = A000010(m) and Od(m) as above."

For positive `n`, `Od(n)` (A000265, offset 1,3) is the largest odd divisor of `n`.
Equivalently, it is `n / 2^e`, where `e` is the exponent of 2 in the prime
factorization of `n`. Mathlib writes this as `ordCompl[2] n`. The Lean definition
also takes the value 0 at 0. The conjecture uses `Od` only at positive arguments.

`phi(n)` (A000010, offset 1,3) is Euler's totient, the number of positive integers
at most `n` that are coprime to `n`, represented by `Nat.totient`. Composite means
`m > 1` and `m` is not prime. Thus `m - 1` is positive and agrees with ordinary
integer subtraction. Lehmer's totient conjecture says that no composite `m` has
`phi(m)` dividing `m - 1`. The words "By Lehmer's totient conjecture" make this
the hypothesis. The conclusion ranges over all composite `m`, independently of
the sequence index and membership in A306828.
-/

namespace OMA.S_oeis_a306828

/-- The odd part of a positive natural number, extended by zero at zero. -/
def od (n : ℕ) : ℕ := ordCompl[2] n

/-- A natural number greater than one that is not prime. -/
def Composite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

/-- Lehmer's totient conjecture excludes composite solutions to `φ(m) ∣ m - 1`. -/
def LehmerTotientConjecture : Prop :=
  ∀ m : ℕ, Composite m → ¬ (m.totient ∣ m - 1)

/-- Under Lehmer's totient conjecture, no composite has the specified equal odd parts. -/
theorem main :
    LehmerTotientConjecture → ∀ m : ℕ, Composite m → od m.totient ≠ od (m - 1) := by
  sorry

end OMA.S_oeis_a306828
