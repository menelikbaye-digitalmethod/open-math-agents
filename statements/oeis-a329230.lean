import Mathlib

/-!
# OEIS A329230: steps for the grasshopper procedure to reach all n positions on a circle

Source: https://oeis.org/A329230
Credit: Sudharsan Rajendiran

The grasshopper procedure: `n` positions are evenly spaced around a circle; a grasshopper hops to
some position (hop `0`); after the `k`-th hop it looks `k` positions clockwise and `k` positions
counterclockwise; if one of these has been visited less often than the other it hops there, and if both
have been visited equally often it hops `k` steps clockwise. A329230(n) is the number of hops needed to
reach all `n` positions. The conjecture (from the Mathematics Stack Exchange link in the entry) is that
`a(n) = n` if and only if `n = 3`, `n = 7`, or `n = 2^k` for some `k ≥ 0`.

Conventions: positions are `0, ..., n-1` (clockwise means adding modulo `n`); by symmetry the first hop
lands at position `0`. `state n k` is the pair (position after hop `k`, visit counts after hop `k`), so the
positions reached after `t` hops are those of `state n k` for `k < t`. Since `t` hops reach at most `t`
positions, `a(n) = n` holds exactly when the first `n` hops (hops `0, ..., n-1`) reach all `n` positions,
i.e. when the set of their positions has `n` elements; we state the conjecture in this form for all
`n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a329230

/-- Hop number `k` on a circle of `n` positions from the state `s` = (position, visit counts). -/
def step (n k : ℕ) (s : ℕ × (ℕ → ℕ)) : ℕ × (ℕ → ℕ) :=
  let r := (s.1 + k) % n
  let l := (s.1 + n - k % n) % n
  let q := if s.2 l < s.2 r then l else r
  (q, Function.update s.2 q (s.2 q + 1))

/-- `state n k`: position and visit counts after hop `k` (hop `0` lands at position `0`). -/
def state (n : ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (0, fun i => if i = 0 then 1 else 0)
  | k + 1 => step n (k + 1) (state n k)

/-- The set of positions reached by the first `t` hops (hops `0, ..., t-1`). -/
def visited (n t : ℕ) : Finset ℕ := (Finset.range t).image fun k => (state n k).1

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((visited n n).card = n ↔ n = 3 ∨ n = 7 ∨ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a329230
