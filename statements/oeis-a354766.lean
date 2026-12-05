import Mathlib

/-!
# OEIS A354766

`1/4` of the total number of integral quadruples `(h, i, j, k) ∈ ℤ⁴` with `h + i + j + k = n` and
`h² + i² + j² + k² = n²`.

OEIS offset: `1,2`.
First terms (`n = 1, 2, 3, ...`):
`1, 2, 4, 2, 7, 8, 7, 2, 13, 14, 13, 8, 13, 14, 28, 2, 19, 26, 19, 14, 28, 26, 25, 8, ...`

Conjectures from Colin Mallows (Jun 12 2022):
Given a natural number `n ≥ 1`, a quad for `n` is a quadruple `q = (h, i, j, k) ∈ ℤ⁴` with
`h + i + j + k = n` and `h² + i² + j² + k² = n²`. A quad `q` is primitive if `gcd(h, i, j, k) = 1`.
Define `pq(n) = A278085(n)` to be the number of distinct primitive quads for `n`, and `tq(n)` to be
the total number of quads for `n` (so `A354766(n) = tq(n) / 4`).

- Conjecture 1: `pq / 4` and `tq / 4` are multiplicative sequences.
- Conjecture 2: When `n = p^k`, `p` prime and `k ≥ 1`:
  - if `p = 2, k = 1` then `pq(n) / 4 = 1` and `tq(n) / 4 = 2`;
  - if `p = 2, k ≥ 2` then `pq(n) / 4 = 0` and `tq(n) / 4 = 2`;
  - if `p = 3, k ≥ 1` then `pq(n) / 4 = n` and `tq(n) / 4 = (3 * n - 1) / 2`;
  - if `p ≡ 5 (mod 6), k ≥ 1` then `pq(n) / 4 = (p + 1) * n / p` and
    `tq(n) / 4 = n + 2 * (n - 1) / (p - 1)`;
  - if `p ≡ 1 (mod 6), k ≥ 1` then `pq(n) / 4 = (p - 1) * n / p` and `tq(n) / 4 = n`.
-/

namespace OMA.S_oeis_a354766

/-- An integral quadruple `(h, i, j, k)` is a quad for `n` if `h + i + j + k = n` and
`h² + i² + j² + k² = n²`. -/
def IsQuad (n : ℕ) (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = (n : ℤ) ∧
  q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = (n : ℤ) ^ 2

/-- An integral quadruple `(h, i, j, k)` is primitive if `gcd(|h|, |i|, |j|, |k|) = 1`. -/
def IsPrimitiveQuad (q : ℤ × ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd (Nat.gcd q.1.natAbs q.2.1.natAbs) (Nat.gcd q.2.2.1.natAbs q.2.2.2.natAbs) = 1

/-- `tq n`: total number of integral quadruples `(h, i, j, k)` with `h + i + j + k = n` and
`h² + i² + j² + k² = n²`. -/
noncomputable def tq (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ × ℤ × ℤ // IsQuad n q}

/-- `pq n` (`A278085 n`): number of primitive quads for `n`. -/
noncomputable def pq (n : ℕ) : ℕ :=
  Nat.card {q : ℤ × ℤ × ℤ × ℤ // IsQuad n q ∧ IsPrimitiveQuad q}

/-- `A354766 n = tq n / 4`. -/
noncomputable def A354766 (n : ℕ) : ℕ :=
  tq n / 4

/-- `pqDiv4 n = pq n / 4`. -/
noncomputable def pqDiv4 (n : ℕ) : ℕ :=
  pq n / 4

/-- Colin Mallows's Conjectures 1 and 2 on `A354766` (`tq / 4`) and `A278085 / 4` (`pq / 4`). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → 4 ∣ tq n ∧ 4 ∣ pq n) ∧
    (A354766 1 = 1 ∧ pqDiv4 1 = 1) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      A354766 (m * n) = A354766 m * A354766 n ∧
      pqDiv4 (m * n) = pqDiv4 m * pqDiv4 n) ∧
    (pqDiv4 2 = 1 ∧ A354766 2 = 2) ∧
    (∀ k : ℕ, 2 ≤ k → pqDiv4 (2 ^ k) = 0 ∧ A354766 (2 ^ k) = 2) ∧
    (∀ k : ℕ, 1 ≤ k → pqDiv4 (3 ^ k) = 3 ^ k ∧ 2 * A354766 (3 ^ k) = 3 * 3 ^ k - 1) ∧
    (∀ p k : ℕ, Nat.Prime p → p % 6 = 5 → 1 ≤ k →
      pqDiv4 (p ^ k) = (p + 1) * p ^ (k - 1) ∧
      (p - 1) * A354766 (p ^ k) = (p - 1) * p ^ k + 2 * (p ^ k - 1)) ∧
    (∀ p k : ℕ, Nat.Prime p → p % 6 = 1 → 1 ≤ k →
      pqDiv4 (p ^ k) = (p - 1) * p ^ (k - 1) ∧
      A354766 (p ^ k) = p ^ k) := by
  sorry

end OMA.S_oeis_a354766
