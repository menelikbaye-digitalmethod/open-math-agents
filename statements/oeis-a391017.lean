import Mathlib

/-!
# A391017: Collatz orbits achieving new minima of a product over terms congruent to 4 mod 6

Source: https://oeis.org/A391017
Credit: @journeyseeker29-dotcom

A391017 lists the starting values `k` of Collatz (3x+1) orbits that achieve a new minimum of
`Product_{j == 4 mod 6 in the orbit of k} (j - 1)/j`.
Data: 1, 3, 7, 9, 25, 27, 33, 39, 57, 123, 219, 505, ...

Conjecture (as recorded in the entry): A391016 is a lower bound of these products.

## Formalization notes

* The Collatz map is `n ↦ n / 2` for even `n` and `n ↦ 3n + 1` for odd `n`.
* The orbit of `k` is `k, T(k), T(T(k)), ...` up to and including the first time it reaches `1`
  (entry examples: the orbit of `3` is `3, 10, 5, 16, 8, 4, 2, 1`; the orbit of `1` is just `1`,
  giving the empty product `1`). The product is only defined for orbits that reach `1`, so the
  statement quantifies over starting values whose orbit reaches `1`, with `N` the first such time.
* A391016 is described only as the decimal expansion of an observed ratio; its listed digits are
  `5, 1, 5, 2, 0, 4, 8, 3, 3, 4, 1, 9`, i.e. `0.515204833419...`. We take the lower bound to be
  the number given by all listed digits, `0.515204833419`. Since the constant has no closed-form
  definition in the source, this is the only precise value available; using it as the bound
  means the statement is at most as strong as the conjecture with the exact constant.
* Products are taken in `ℚ`.
-/

namespace OMA.S_oeis_a391017

/-- The Collatz map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The product of `(j - 1) / j` over the terms `j ≡ 4 (mod 6)` among the first `N + 1` terms
`collatz^[i] k`, `0 ≤ i ≤ N`, of the orbit of `k`. -/
def orbitProduct (k N : ℕ) : ℚ :=
  ∏ i ∈ Finset.range (N + 1),
    if (collatz^[i] k) % 6 = 4 then (((collatz^[i] k : ℕ) : ℚ) - 1) / (collatz^[i] k : ℕ) else 1

/-- The listed digits of A391016: `0.515204833419`. -/
def a391016 : ℚ := 515204833419 / 10 ^ 12

/-- Conjecture: for every starting value `k ≥ 1` whose Collatz orbit reaches `1` (first at step
`N`), the product over the orbit terms congruent to `4` mod `6` is at least A391016. -/
theorem main : ∀ k N : ℕ, 1 ≤ k → collatz^[N] k = 1 → (∀ i < N, collatz^[i] k ≠ 1) →
    a391016 ≤ orbitProduct k N := by
  sorry

end OMA.S_oeis_a391017
