import Mathlib

/-!
# A302993: number of unitary abundant numbers below 10^n

Source: https://oeis.org/A302993
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A divisor `d` of `k` is unitary when `gcd(d, k/d) = 1`; `usigma(k)` is the sum of the unitary
divisors of `k`, and `k` is unitary abundant when `usigma(k) > 2k` (A034683: 30, 42, 66, 70,
78, 102, ...). A302993(n) (offset 1) is the number of unitary abundant numbers below `10^n`:
0, 5, 64, 691, 7011, 70030, 699597, 7005450, 70048740, 700321813, ...

Conjecture (formula section of the entry): "Lim_{n->oo} a(n)/10^n = 0.07... is the density of
unitary abundant numbers."

Formalization notes:
* The statement is that `a(n)/10^n` converges and that its limit `d` has decimal expansion
  starting with `0.07`, that is `0.07 <= d < 0.08` (the last listed term gives
  `a(17)/10^17 = 0.0700341...`).
* `usigma 0 = 0`, so `0` is not counted; with this definition `a(1), ..., a(5)` equal the
  listed terms 0, 5, 64, 691, 7011.
-/

namespace OMA.S_oeis_a302993

/-- The sum of the unitary divisors of `k`. -/
def usigma (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)), d

/-- A302993(n): the number of unitary abundant numbers below `10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter (fun k => 2 * k < usigma k)).card

/-- `a(n)/10^n` converges to a limit `d` with `0.07 ≤ d < 0.08`. -/
theorem main :
    ∃ d : ℝ, 0.07 ≤ d ∧ d < 0.08 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a302993
