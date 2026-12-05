import Mathlib

/-!
# A245800: a(n) is the least number k such that Sum_{j=S(n)+1..S(n)+k} 1/j >= 1/2, where
S(n) = Sum_{i=1..n-1} a(i) and S(1) = 0.

Source: https://oeis.org/A245800
Credit: @Squee451

Data (offset 1): 1, 1, 2, 3, 5, 9, 14, 24, 39, 64, 106, 175, 288, 475, 783, 1291, 2129, 3510, ...

Conjecture 2 (in the entry's comments; the entry is by Rob van den Tillaart, Aug 22 2014): If the
summation threshold is set to log(phi) = 0.4812118250..., then the Fibonacci sequence is
generated.

Conventions.
* `blockSum s k` is the sum of the next `k` reciprocals after `s` of them have been used:
  `1/(s+1) + ... + 1/(s+k)`. For a threshold `R`, `blockLength R s` is the least `k ≥ 1` with
  `blockSum s k ≥ R`, `elapsed R n` is `S(n+1)` (the number of reciprocals used by the first `n`
  terms), and `greedy R n` is the n-th term of the sequence generated with threshold `R`, for
  `n ≥ 1`. With `R = 1/2` this is the sequence of the title.
* `phi` is the golden ratio `(1 + sqrt 5)/2` (Mathlib's `Real.goldenRatio`), `log` is the natural
  logarithm, and the Fibonacci sequence is `Nat.fib` (1, 1, 2, 3, 5, ... from index 1), matching
  the sequence's offset 1.
* Conjecture 1 of the entry (the limiting ratio for a general threshold) is not part of this
  statement.
-/

namespace OMA.S_oeis_a245800

/-- `1/(s+1) + ... + 1/(s+k)`. -/
noncomputable def blockSum (s k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (1 : ℝ) / ((s + j + 1 : ℕ) : ℝ)

/-- The least `k ≥ 1` such that the next `k` reciprocals after the first `s` sum to at least `R`. -/
noncomputable def blockLength (R : ℝ) (s : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ R ≤ blockSum s k}

/-- The number of reciprocals used by the first `n` terms. -/
noncomputable def elapsed (R : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => elapsed R n + blockLength R (elapsed R n)

/-- The n-th term (`n ≥ 1`) of the sequence generated with threshold `R`. -/
noncomputable def greedy (R : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockLength R (elapsed R n)

theorem main : ∀ n : ℕ, 1 ≤ n → greedy (Real.log Real.goldenRatio) n = Nat.fib n := by
  sorry

end OMA.S_oeis_a245800
