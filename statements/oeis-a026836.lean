import Mathlib

/-!
# A026836: Alternating row sums and the false theta series A199918

Source: https://oeis.org/A026836

`1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, …`
(offset `1`): triangular array `T(n, k)` (`n ≥ 1`, `1 ≤ k ≤ n`) counting the number of partitions
of `n` into distinct parts whose greatest part is `k`.

Conjecture (George Beck, Jan 13 2019): `A199918(n) = Sum_{k=1..n} (-1)^(n - k) * T(n, k)` for all
`n ≥ 1`, where `A199918` is the expansion of the false theta series variation of Euler's
pentagonal number series `Sum_{m ≥ 1} Kronecker(-24, m) * x^((m^2 - 1) / 24)`.

## Encoding

* `T n k` is the number of `P : Nat.Partition n` with `P.parts.Nodup` and greatest part
  `P.parts.toFinset.sup id = k`.
* `kroneckerNeg24 m` is the Kronecker symbol `(-24 / m)` for `m : ℕ`: `1` for
  `m % 24 ∈ {1, 5, 7, 11}`, `-1` for `m % 24 ∈ {13, 17, 19, 23}`, and `0` otherwise.
* `a199918 n` is `kroneckerNeg24 m` when `24 * n + 1 = m * m` (`m = Nat.sqrt (24 * n + 1)`), and
  `0` otherwise.
* `main` states `∀ n : ℕ, 1 ≤ n → a199918 n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (T n k : ℤ)`.
-/

namespace OMA.S_oeis_a026836

/-- A026836 (offset `1`): number of partitions of `n` into distinct parts whose greatest part
is `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun P => P.parts.Nodup ∧ P.parts.toFinset.sup id = k)).card

/-- Kronecker symbol `(-24 / m)` for `m : ℕ`. -/
def kroneckerNeg24 (m : ℕ) : ℤ :=
  if m % 24 = 1 ∨ m % 24 = 5 ∨ m % 24 = 7 ∨ m % 24 = 11 then 1
  else if m % 24 = 13 ∨ m % 24 = 17 ∨ m % 24 = 19 ∨ m % 24 = 23 then -1
  else 0

/-- A199918 (offset `0`): coefficient of `x ^ n` in the false theta series
`Sum_{m ≥ 1} Kronecker(-24, m) * x ^ ((m ^ 2 - 1) / 24)`. -/
def a199918 (n : ℕ) : ℤ :=
  let m := Nat.sqrt (24 * n + 1)
  if m * m = 24 * n + 1 then kroneckerNeg24 m else 0

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a199918 n = ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (T n k : ℤ) := by
  sorry

end OMA.S_oeis_a026836
