import Mathlib

/-!
# A permanent identity with Bernoulli numbers

Source: https://mathoverflow.net/questions/403386
Credit: @jarrettbranch

Z.-W. Sun: *Conjecture 1. For any positive integer `n`, we have
`per [⌊(2j - k)/n⌋]_{1 ≤ j,k ≤ n} = 2(2^{n+1} - 1) B_{n+1}`*, where `B_m` are the Bernoulli numbers
(so the right side is a Genocchi number up to sign; it vanishes for even `n`).

Conventions:
* Rows and columns are indexed by `Fin n`, `j` standing for `j + 1`; `⌊x/n⌋` is integer division
  (`Int.ediv`, the floor for `n > 0`). The permanent is `Matrix.permanent`, in `ℤ`.
* `B_{n+1}` is Mathlib's `bernoulli (n + 1)` (the sign convention for `B_1` does not matter, as
  `n + 1 ≥ 2`). `main` states Conjecture 1.
-/

namespace OMA.S_mo_403386

/-- Conjecture 1 of mo-403386. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (((Matrix.of fun j k : Fin n =>
        (2 * ((j : ℤ) + 1) - ((k : ℤ) + 1)) / (n : ℤ)).permanent : ℤ) : ℚ) =
      2 * (2 ^ (n + 1) - 1) * bernoulli (n + 1) := by
  sorry

end OMA.S_mo_403386
