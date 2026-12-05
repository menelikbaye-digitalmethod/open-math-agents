import Mathlib

/-!
# A105151: Greatest numerator among the n! ratios equal to the continued fractions which have the permutations of (1,2,3,...,n) for terms.

Source: https://oeis.org/A105151
Credit: @VestigeClub

## The conjecture

OEIS A105151 (offset 1) is the sequence `1, 3, 11, 48, 253, 1576, 11331, ...` giving, for
`n >= 1`, the maximum reduced numerator among the `n!` rational numbers `[p(1); p(2), ..., p(n)]`
as `p` ranges over all permutations of `(1, 2, ..., n)`.
Its FORMULA section states:

> Conjecture: a(n) = n*a(n-1) + (n-1)*a(n-3) + a(n-4).
> - _Mark van Hoeij_, Jul 08 2024

## Definitions

* `cfVal : List ℕ → ℚ` evaluates a finite simple continued fraction `[p_1; p_2, ..., p_k]` as
  `p_1 + 1 / (p_2 + 1 / (... + 1 / p_k))` in `ℚ`.
* `a n` (for `n >= 1`) takes the maximum of `(cfVal p).num.natAbs` over all permutations `p`
  of `List.range' 1 n = [1, 2, ..., n]`. Since every entry of `p` is positive, `cfVal p > 0`,
  so `(cfVal p).num.natAbs` is the exact reduced numerator of the rational number `cfVal p`.
* `theorem main` states Mark van Hoeij's recurrence `a n = n * a (n - 1) + (n - 1) * a (n - 3) + a (n - 4)`
  for all `n >= 5` (the full range where `n - 4 >= 1` stays within offset 1).
-/

namespace OMA.S_oeis_a105151

/-- Exact rational value of the finite simple continued fraction `[x_1; x_2, ..., x_k]`. -/
def cfVal : List ℕ → ℚ
  | [] => 0
  | [x] => (x : ℚ)
  | x :: xs => (x : ℚ) + (cfVal xs)⁻¹

/-- OEIS A105151(n) for `n >= 1`: greatest reduced numerator of `cfVal p` over all
permutations `p` of `[1, 2, ..., n]`. -/
def a (n : ℕ) : ℕ :=
  ((List.range' 1 n).permutations.map (fun p => (cfVal p).num.natAbs)).foldr max 0

theorem main : ∀ n : ℕ, 5 ≤ n →
    a n = n * a (n - 1) + (n - 1) * a (n - 3) + a (n - 4) := by
  sorry

end OMA.S_oeis_a105151
