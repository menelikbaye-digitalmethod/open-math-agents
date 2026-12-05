import Mathlib

/-!
# A sum related to the Johnson association scheme

Source: https://mathoverflow.net/questions/118386

The question considers, for non-negative integers `n, a, b, c`, the sum
`S(n, a, b, c) = ∑_{k ≥ 0} (-1)^k (n choose k) ((a - k) choose (a - b)) ((c + k) choose b)`
and asks whether it has a simpler (closed) form. An answer argues that there is likely no
expression as a simple product, because the sum takes prime values (up to sign): in the case
`n, a, b, c = 9, 4, 3, 6` the sum has four non-zero terms and equals `-3889`, the negative of a
prime number, and two more prime cases are `19, 14, 4, 26` and `19, 14, 4, 23`.

`main` states exactly these computed facts of the answer: `S(9, 4, 3, 6) = -3889` with `3889`
prime, and `S(19, 14, 4, 26)`, `S(19, 14, 4, 23)` are prime numbers. A disproof would mean that
one of these values is not as claimed in the answer. The open-ended question (is there a simpler
form?) is not formalized.

Formalization notes:
* The sum is finite: the factor `n choose k` vanishes for `k > n`, so `k` ranges over
  `0, ..., n` (`Finset.range (n + 1)`).
* `(a - k) choose (a - b)` is the usual combinatorial binomial coefficient, which is `0` when the
  upper index `a - k` is negative, i.e. when `k > a` (this is the convention under which the
  answer counts four non-zero terms for `9, 4, 3, 6`). It is written as
  `if k ≤ a then Nat.choose (a - k) (a - b) else 0`. In all three cases `b ≤ a`, so the natural
  subtraction `a - b` is the true difference.
* The sum is computed in `ℤ` because of the signs `(-1)^k`.
-/

namespace OMA.S_mo_118386

/-- `S(n, a, b, c) = ∑_{k=0}^{n} (-1)^k (n choose k) ((a - k) choose (a - b)) ((c + k) choose b)`,
with `(a - k) choose (a - b) = 0` when `k > a`. -/
def S (n a b c : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1) ^ k * (n.choose k : ℤ) * ((if k ≤ a then (a - k).choose (a - b) else 0 : ℕ) : ℤ) *
      ((c + k).choose b : ℤ)

/-- The computed values of the answer: `S(9,4,3,6) = -3889` with `3889` prime, and the sums for
`19, 14, 4, 26` and `19, 14, 4, 23` are prime. -/
theorem main :
    S 9 4 3 6 = -3889 ∧ Nat.Prime 3889 ∧
    (∃ p : ℕ, p.Prime ∧ S 19 14 4 26 = p) ∧
    (∃ p : ℕ, p.Prime ∧ S 19 14 4 23 = p) := by
  sorry

end OMA.S_mo_118386
