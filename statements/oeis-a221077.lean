import Mathlib

/-!
# OEIS A221077

E.g.f.: `Sum_{n >= 0} tanh(n * x)^n`.

Since `tanh(x) = u / (2 + u)` with `u = exp(2 * x) - 1`, we have
`tanh(x)^m = Sum_{j >= m} (-1)^(j - m) * C(j - 1, m - 1) * 2^(-j) * u^j` for `m >= 1`,
and `n! * [x^n] u^j = 2^n * j! * S(n, j)`, so for `m >= 1`:
`n! * [x^n] tanh(x)^m = Sum_{j = m..n} (-1)^(j - m) * C(j - 1, m - 1) * 2^(n - j) * j! * S(n, j)`,
and `a(n) = Sum_{m = 0..n} m^n * (n! * [x^n] tanh(x)^m)`.
This is the formula of the tan version oeis-a221078 without its sign `(-1)^((n - m) / 2)`.
(First terms, offset 0: `1, 1, 8, 160, 5888, 345856, 29677568, 3502489600, ...`)

Conjecture (Peter Bala, Jun 01 2022), verbatim:
Let p be prime. The sequence obtained by reducing a(n) modulo p for n >= 1 is purely
periodic with period p - 1. For example, modulo 7 the sequence becomes
[1, 1, 6, 1, 0, 4, 1, 1, 6, 1, 0, 4, 1, 1, 6, 1, 0, 4 ...], with an apparent period of 6.

Reading: for every prime `p` (no prime is excluded in the text), the residues of
`a(1), a(2), a(3), ...` modulo `p` repeat with period `p - 1`, that is
`a(n + (p - 1)) ≡ a(n) (mod p)` for all `n >= 1`. This only asks that `p - 1` be a period
(not necessarily the least one), which is implied by any stronger reading, as in the
formalization of the sibling oeis-a221078.
-/

namespace OMA.S_oeis_a221077

/-- `j! * S(n, j) = Sum_{r = 0..j} (-1)^(j - r) * binomial(j, r) * r^n`. -/
def stirling2Fact (n j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - r) * (Nat.choose j r : ℤ) * (r : ℤ) ^ n

/-- `n! * [x^n] tanh(x)^m`. -/
def tanhPowCoeff (m n : ℕ) : ℤ :=
  if m = 0 then (if n = 0 then 1 else 0)
  else
    ∑ j ∈ Finset.Icc m n,
      (-1 : ℤ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℤ) * 2 ^ (n - j) * stirling2Fact n j

/-- Sequence A221077: `a(n) = Sum_{m = 0..n} m^n * (n! * [x^n] tanh(x)^m)`. -/
def a (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1), (m : ℤ) ^ n * tanhPowCoeff m n

theorem main :
    ∀ p n : ℕ, p.Prime → 1 ≤ n → a (n + (p - 1)) ≡ a n [ZMOD p] := by
  sorry

end OMA.S_oeis_a221077
