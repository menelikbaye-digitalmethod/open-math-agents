import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-!
# A generalization of a formula of Shimura

Source: https://mathoverflow.net/questions/134653
Credit: @yhay81

The question asks for a `GL(3)` or `GL(N)` analogue of Shimura's formula
`L(s, Ad φ) = ζ(2s) ∑ a(n²) n^(-s)` for a `GL(2)` form with coefficients `a(n)`, `a(1) = 1`.
A comment explains that for `n = 2` the coefficients are pretty because
`a(p^k)² - a(p^(k-1))² = a(p^(2k))` for `p` prime.

At a prime `p` not dividing the level (the comment notes that Shimura's formula needs
square-free level and trivial nebentypus), the normalized Hecke eigenvalues satisfy
`a(p⁰) = 1` and `a(p^(k+1)) = a(p) a(p^k) - a(p^(k-1))`. Stated here is the comment's
identity as a consequence of this recursion alone: for every commutative ring `R`, every
`x : R` and every sequence `u` with `u 0 = 1`, `u 1 = x` and `u (k+2) = x u (k+1) - u k`
(so `u k` plays the role of `a(p^k)` and `x` of `a(p)`), we have
`u k ^ 2 - u (k-1) ^ 2 = u (2k)` for all `k ≥ 1`.

Not stated here: the automorphic forms themselves and the recursion for their coefficients,
Shimura's formula, and the `GL(3)` / `GL(N)` question.
-/

namespace OMA.S_mo_134653

theorem main :
    ∀ (R : Type) [CommRing R] (x : R) (u : ℕ → R),
      u 0 = 1 → u 1 = x → (∀ k, u (k + 2) = x * u (k + 1) - u k) →
        ∀ k : ℕ, 1 ≤ k → u k ^ 2 - u (k - 1) ^ 2 = u (2 * k) := by
  sorry

end OMA.S_mo_134653
