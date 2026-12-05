import Mathlib

/-!
# Splitting natural numbers into subsets with sums equal to A066258

Source: https://mathoverflow.net/questions/463359
Credit: @CydeWeys

Let `F(n) = Nat.fib n` be the Fibonacci numbers (`F(0) = 0, F(1) = 1`), let `a(n) = F(n)^2 * F(n+1)`
be OEIS A066258, and let `b(n)` be OEIS A345253 (the maximal Fibonacci tree: `b(0) = 0`, and for
`n ≥ 1` obtained by the standard PARI/GP recurrence scanning bits of `n` from least to most
significant). Define `c(m)` by

* `c(2n + 1) = b(2^(n + 1) - 1) + ∑_{i=1}^n ∑_{j=1}^{4^i / 2} b(2^(n + i + 1) - 4^i + j - 1)`,
* `c(2n) = b(2^(n + 1) - 2) + ∑_{i=1}^{n - 1} ∑_{j=1}^{4^i} b(2^(n + i + 1) - 2 * 4^i + j - 1)`.

The question conjectures that `c(m) = a(m)` for every `m` and that each index `k` (term `b(k)`)
is used at most once across all summations `c(m)`.
-/

namespace OMA.S_mo_463359

/-- OEIS A066258: `F(n)^2 * F(n + 1)`. -/
def a (n : ℕ) : ℕ :=
  Nat.fib n ^ 2 * Nat.fib (n + 1)

/-- Single binary-digit transition step for OEIS A345253. -/
def bStep (bit : Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := (p.2 + 1, p.1 + p.2)
  if bit then (q.2, q.1 + q.2) else q

/-- Iterative loop processing the binary digits of `n` from least to most significant bit. -/
def bLoop : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | n + 1, p => bLoop ((n + 1) / 2) (bStep (decide ((n + 1) % 2 = 1)) p)
decreasing_by omega

/-- OEIS A345253 (`b(0) = 0`, and for `n ≥ 1` the label at node `n` of the maximal Fibonacci tree). -/
def b (n : ℕ) : ℕ :=
  (bLoop n (0, 0)).2

/-- All index values `k` whose `b k` terms appear in the summation for `c m`. -/
def indices (m : ℕ) : List ℕ :=
  if m % 2 = 1 then
    let n := m / 2
    [2 ^ (n + 1) - 1] ++
      ((List.range' 1 n).flatMap fun i =>
        (List.range' 1 (4 ^ i / 2)).map fun j => 2 ^ (n + i + 1) - 4 ^ i + j - 1)
  else
    let n := m / 2
    [2 ^ (n + 1) - 2] ++
      ((List.range' 1 (n - 1)).flatMap fun i =>
        (List.range' 1 (4 ^ i)).map fun j => 2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1)

/-- The subset sum `c(m)` defined in MathOverflow 463359. -/
def c (m : ℕ) : ℕ :=
  if m % 2 = 1 then
    let n := m / 2
    b (2 ^ (n + 1) - 1) +
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (4 ^ i / 2),
        b (2 ^ (n + i + 1) - 4 ^ i + j - 1)
  else
    let n := m / 2
    b (2 ^ (n + 1) - 2) +
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 (4 ^ i),
        b (2 ^ (n + i + 1) - 2 * 4 ^ i + j - 1)

/-- Both conjectures: `c m = a m` for all `m`, and no index `k` is ever repeated within or
across the summations `c m`. -/
theorem main :
    (∀ m : ℕ, c m = a m) ∧
    (∀ M : ℕ, ((List.range M).flatMap indices).Nodup) := by
  sorry

end OMA.S_mo_463359
