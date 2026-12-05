import Mathlib

/-!
# A127789: record residues 2^h(n) / (3^t(n) n) in the 3x+1 problem

Source: https://oeis.org/A127789
Credit: @jarrettbranch

A127789 lists the record indices of `2^h(n)/(3^t(n)*n)`, where `h` and `t` are the numbers of
halving and tripling steps in the `3x+1` problem: `1, 3, 7, 9, 505, 559, 745, 993`. The entry
records: *Eric Roosendaal calls 2^j / (n*3^k) the residue of n and conjectures that 993 yields the
highest residue.*

Conventions:
* The `3x+1` map is `n ↦ n / 2` for even `n` and `n ↦ 3n + 1` for odd `n`. If `n ≥ 1` first
  reaches `1` after `k` steps, then `h` is the number of even values among `n, f(n), ...,
  f^[k-1](n)` (halving steps) and `t = k - h` (tripling steps).
* The residue is only defined for `n` that reach `1`, so `main` compares those. For `993`:
  `h = 61` and `t = 32`, so its residue is `2^61 / (3^32 * 993)`.
-/

namespace OMA.S_oeis_a127789

/-- The `3x+1` map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The number of halving steps among the first `k` steps of the trajectory of `n`. -/
def halvings (n k : ℕ) : ℕ := ((Finset.range k).filter (fun i => collatz^[i] n % 2 = 0)).card

/-- Roosendaal's conjecture (OEIS A127789): `993` has the highest residue. For every `n ≥ 1` that
first reaches `1` after `k` steps, `2^h / (3^t * n) ≤ 2^61 / (3^32 * 993)`. -/
theorem main : ∀ n k : ℕ, 1 ≤ n → collatz^[k] n = 1 → (∀ i < k, collatz^[i] n ≠ 1) →
    ((2 : ℚ) ^ halvings n k / (3 ^ (k - halvings n k) * n)) ≤ (2 : ℚ) ^ 61 / (3 ^ 32 * 993) := by
  sorry

end OMA.S_oeis_a127789
