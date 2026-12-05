import Mathlib

/-!
# OEIS A325638: sigma(m) as a base-2 carryless product of 2m and some k

Source: https://oeis.org/A325638
Credit: Sudharsan Rajendiran

A325638 lists the numbers `m` such that `sigma(m)` can be obtained as the base-2 carryless product
(A048720, multiplication of binary polynomials over GF(2)) of `2m` and some `k`. The entry
(Antti Karttunen) conjectures that all terms are even (which would imply that there are no odd
perfect numbers). We state: every `m ≥ 1` with `sigma(m) = clmul (2m) k` for some `k` is even.

Conventions: `sigma m = ∑ d ∈ Nat.divisors m, d`. The carryless product `clmul a b` is the XOR of
`a * 2^i` over the set bits `i` of `b`, computed by `cl` with fuel: `cl (f+1) a b` XORs `a` (if `b`
is odd) with `cl f (2a) (b/2)`; fuel `b` suffices since `b` halves at each step.
-/

namespace OMA.S_oeis_a325638

/-- The sum of divisors of `m`. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ Nat.divisors m, d

/-- Fuel-based carryless (GF(2)-polynomial) multiplication. -/
def cl : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ cl f (2 * a) (b / 2)

/-- The base-2 carryless product of `a` and `b` (A048720). -/
def clmul (a b : ℕ) : ℕ := cl b a b

theorem main : ∀ m : ℕ, 0 < m → (∃ k : ℕ, clmul (2 * m) k = sigma m) → Even m := by
  sorry

end OMA.S_oeis_a325638
