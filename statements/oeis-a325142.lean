import Mathlib

/-!
# A325142: the centered Goldbach partition of `2n`

Source: https://oeis.org/A325142
Credit: @gaudinfrederic

Definition (OEIS): `a(n) = k` if `(n - k, n + k)` is the centered
Goldbach partition of `2n` — a Goldbach partition `(p, q)` of `N = 2n`
with `p = n - k`, `q = n + k`, `k ≥ 0` minimal — and `-1` otherwise.

Conjecture (verbatim in the comments of A325142, M. F. Hasler):
according to Goldbach's conjecture, any even `N = 2n > 2` has a
Goldbach partition, which is necessarily of the form `p = n - k`,
`q = n + k` — so `a(n) ≥ 0` for all `n ≥ 2` (Goldbach's conjecture in
this entry's centered form).

## Encoding

* `∃ k, (n - k).Prime ∧ (n + k).Prime` is exactly "a centered Goldbach
  partition of `2n` exists" (`n - k` saturating at `0`, which is not
  prime, so `k ≤ n` is automatic).
-/

namespace OMA.S_oeis_a325142

/-- The conjecture of A325142 (Goldbach's conjecture in centered form):
for every `n ≥ 2`, `2n` has a Goldbach partition `(n - k, n + k)` —
equivalently `a(n) ≥ 0`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ,
      (n - k).Prime ∧ (n + k).Prime := by
  sorry

end OMA.S_oeis_a325142
