import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Lattice.Nat

/-!
# On the smallest positive solution of `x! ≡ (2x)! (mod N)`

Source: https://mathoverflow.net/questions/487112.
Credit: @yhay81

For a natural number `N` the question defines `ρ(N)` as the smallest positive solution `x` of
`x! ≡ (2x)! (mod N)`. It asks whether closed-form properties of `ρ` are known (Q1) and whether
there is a sufficiently large set of primes with `ρ(p) = O(p^C)` for a constant `C < 1` (Q2).

A comment on the question makes one precise claim: for the primes `p` of OEIS A055939,
taking `x = (p-1)/2` gives `(2x)! ≡ x! ≡ -1 (mod p)`, so `ρ(p) ≤ (p-1)/2`. The argument uses
only that `((p-1)/2)! ≡ -1 (mod p)` (with Wilson's theorem `(p-1)! ≡ -1`), so the claim is
stated here for every odd prime `p` with `((p-1)/2)! ≡ -1 (mod p)`, instead of through the
OEIS reference. `ρ(N)` is the infimum of the set of
positive solutions (a solution always exists, `x = N`, as the question notes).

Not stated here: Q1 and Q2, which remain open in the source.
-/

namespace OMA.S_mo_487112

/-- For an odd prime `p` with `((p-1)/2)! ≡ -1 (mod p)`, the smallest positive solution of
`x! ≡ (2x)! (mod p)` is at most `(p-1)/2`. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p →
    Int.ModEq (p : ℤ) (((p - 1) / 2).factorial : ℤ) (-1) →
      sInf {x : ℕ | 0 < x ∧ Int.ModEq (p : ℤ) (x.factorial : ℤ) ((2 * x).factorial : ℤ)}
        ≤ (p - 1) / 2 := by
  sorry

end OMA.S_mo_487112
