import Mathlib

/-!
# OEIS A381240: indices of records in A381096

Source: https://oeis.org/A381240
Credit: Sudharsan Rajendiran

A381240 lists the indices of records in A381096, where (as stated in A381240)
`A381096(k) = k - phi(k) - tau(k / rad(k))` with `phi` = A000010, `tau` = A000005 and
`rad` = A007947, and `A381096(1) = 0`. Equivalently, `A381096(n)` counts the `k ≤ n` sharing a
factor with `n` that are not divisors of `n` with the same squarefree kernel as `n`. The sequence
starts 1, 6, 10, 12, 14, 18, ... The OEIS entry states two conjectures:
1. for `i > 1`, the primorial `A002110(i)` (product of the first `i` primes) is a term;
2. the intersection with the powerful numbers A001694 (i.e. with A286708) is `{900, 1800}`.

Conventions: the formula is computed in `ℕ`; for `n > 1` the subtraction does not truncate (the
divisors `d` of `n` with `rad d = rad n` number `tau(n / rad n)` and are not coprime to `n`), and for
`n = 1` truncated subtraction gives `0 = A381096(1)`. An index `n ≥ 1` is a record if
`A381096(j) < A381096(n)` for all `1 ≤ j < n` (so `1` is the first term). A381240 terms other than `1`
are not prime powers, so the intersection with A286708 (powerful numbers that are not prime powers)
is the set of terms `n > 1` that are powerful; conjecture 2 is stated in that form.
`rad n` is the product of the prime factors of `n`, and `n` is powerful if `p^2 ∣ n` for every
prime `p ∣ n`.
-/

namespace OMA.S_oeis_a381240

/-- rad(n) = A007947(n): the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- A381096(n) = n - phi(n) - tau(n / rad(n)) (with value `0` at `n = 1`). -/
def f (n : ℕ) : ℕ :=
  n - Nat.totient n - (n / rad n).divisors.card

/-- `n` is a term of A381240: an index of a record of A381096. -/
def IsRecordIndex (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j < n → f j < f n

/-- A002110(i): the product of the first `i` primes. -/
noncomputable def A002110 (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

/-- `n` is powerful (A001694): every prime divisor of `n` divides it at least squared. -/
def Powerful (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

theorem main :
    (∀ i : ℕ, 1 < i → IsRecordIndex (A002110 i)) ∧
      ∀ n : ℕ, 1 < n → (IsRecordIndex n ∧ Powerful n ↔ n = 900 ∨ n = 1800) := by
  sorry

end OMA.S_oeis_a381240
