import Mathlib

/-!
# OEIS A225302: smallest prime p with n(p-1)-1 and n(p+1)+1 both prime, or 0

Source: https://oeis.org/A225302
Credit: Sudharsan Rajendiran

A225302(n) (offset 1) is the smallest prime `p` such that `n(p-1)-1` and `n(p+1)+1` are both prime,
or `0` if no such `p` exists. Charles R Greathouse IV (May 2013) observed that `a(n) = 0` if
`n ≡ 1 (mod 3)` and none of the pairs `{n-1, 3n+1}`, `{2n-1, 4n+1}`, `{n+1, n+2}` has both members
prime, and that on Dickson's conjecture this if can be replaced by if and only if. We state the
resulting (open) equivalence for all `n ≥ 1`.

Conventions: `a(n) = 0` exactly when there is no prime `p` with both numbers prime, so we state
the claim directly in terms of the nonexistence of such `p`. Natural-number subtraction is harmless:
for `n ≥ 1` and prime `p` we have `n(p-1) ≥ 1`, and `n - 1`, `2n - 1` are the usual values.
-/

namespace OMA.S_oeis_a225302

/-- `p` is a witness for `n`: `p`, `n(p-1)-1` and `n(p+1)+1` are all prime. -/
def Witness (n p : ℕ) : Prop :=
  p.Prime ∧ (n * (p - 1) - 1).Prime ∧ (n * (p + 1) + 1).Prime

/-- Greathouse's criterion: `n ≡ 1 (mod 3)` and none of the pairs `{n-1, 3n+1}`,
`{2n-1, 4n+1}`, `{n+1, n+2}` has both members prime. -/
def Crit (n : ℕ) : Prop :=
  n % 3 = 1 ∧ ¬ ((n - 1).Prime ∧ (3 * n + 1).Prime) ∧
    ¬ ((2 * n - 1).Prime ∧ (4 * n + 1).Prime) ∧ ¬ ((n + 1).Prime ∧ (n + 2).Prime)

/-- For every `n ≥ 1`, `a(n) = 0` (no witness prime exists) if and only if Greathouse's
criterion holds. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ((¬ ∃ p, Witness n p) ↔ Crit n) := by
  sorry

end OMA.S_oeis_a225302
