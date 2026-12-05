import Mathlib

/-!
# OEIS A094405: a(n) = (sum of previous terms) mod n, for an arbitrary seed

Source: https://oeis.org/A094405
Credit: Sudharsan Rajendiran

A094405 is defined by `a(1) = 1` and `a(n) = (a(1) + ... + a(n-1)) mod n` for `n ≥ 2`. Zak Seidov
conjectured (Feb 24 2006) that for any seed `a(1)` the sequence
`a(n) = (sum of previous terms) mod n` ends with a repeating constant (verified for seeds
`a(1) = 1, ..., 941`). We state this for every positive integer seed `m`: the sequence is
eventually constant.

Conventions: `step m n = (a(n), a(1) + ... + a(n))` for the sequence with seed `a(1) = m`, indexed
from 1 as in OEIS (the value at index 0 is an unused dummy `(0, 0)`); `seq m n = a(n)`. A094405
itself is `seq 1`.
-/

namespace OMA.S_oeis_a094405

/-- `step m n = (a(n), a(1) + ... + a(n))` for the sequence with `a(1) = m` and
`a(n) = (a(1) + ... + a(n-1)) mod n` for `n ≥ 2`; index 0 is a dummy. -/
def step (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (m, m)
  | n + 2 =>
    let p := step m (n + 1)
    (p.2 % (n + 2), p.2 + p.2 % (n + 2))

/-- The `n`-th term (`n ≥ 1`) of the sequence with seed `a(1) = m`; `seq 1` is A094405. -/
def seq (m n : ℕ) : ℕ := (step m n).1

/-- Seidov's conjecture: for every positive seed the sequence is eventually constant. -/
theorem main : ∀ m : ℕ, 1 ≤ m → ∃ c N : ℕ, ∀ n ≥ N, seq m n = c := by
  sorry

end OMA.S_oeis_a094405
