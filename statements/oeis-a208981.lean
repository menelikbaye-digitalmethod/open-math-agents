import Mathlib

/-!
# A208981: Number of iterations required to reach a power of 2 in the 3x+1 sequence starting at n.

Source: https://oeis.org/A208981
Credit: @Cameron-Lyons

The comments of A208981 carry one conjecture:

*The statement that all paths must eventually reach a power of 2 is equivalent to the Collatz
conjecture.*

The conjecture stated is that every path reaches a power of 2. The map is the one of the entry's
formula: *f_r(x) = f_{r-1}(x)/2 if f_{r-1}(x) is even, else f_r(x) = 3*f_{r-1}(x) + 1*, starting
from f_0(x) = x for an integer x > 0. `main` says that for every `n ≥ 1` some iterate
`collatz^[k] n` is a power of 2 (`2 ^ m` with `m ≥ 0`, so 1 counts, as a(1) = a(2) = 0 shows).

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a208981

/-- One step of the 3x+1 map: halve an even number, send an odd `x` to `3x + 1`. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k m : ℕ, collatz^[k] n = 2 ^ m := by
  sorry

end OMA.S_oeis_a208981
