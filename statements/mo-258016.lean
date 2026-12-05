import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD

/-!
# The probability of having `ω(z_1 ⋯ z_κ) < κ`

Source: https://mathoverflow.net/questions/258016.
Credit: @yhay81

The question starts from `2k` integers `x_1, ..., x_k, y_1, ..., y_k` and looks for an integer
`a` with `gcd(a + x_i, a + y_i) > 1` for every `i ∈ [1, k]`. It states that this is certainly
possible when, for each `κ ∈ [1, k]`, the product of any `κ` of the differences `y_i - x_i`
has at least `κ` distinct prime factors: by Hall's theorem one can attach to each `i` a prime
`p_i ∣ y_i - x_i` with the `p_i` pairwise distinct, and the Chinese remainder theorem then
gives `a ≡ -x_i (mod p_i)` for all `i`. That claim is stated here: the number of distinct
prime factors of an integer `m` is the number of primes dividing `|m|` (`Nat.primeFactors`,
which is empty for `m = 0`), and the hypothesis is required for every set `S` of indices
(for `S = ∅` it holds trivially).

Not stated here: the probabilistic question (for random `z_1, ..., z_k ∈ [1, N]`, the
probability that every product of `κ` of them has at least `κ` distinct prime factors), which
the source leaves open.
-/

namespace OMA.S_mo_258016

/-- If for every set `S` of indices the product of the differences `y_i - x_i`, `i ∈ S`, has at
least `|S|` distinct prime factors, then some integer `a` has `gcd(a + x_i, a + y_i) > 1` for
all `i`. -/
theorem main : ∀ (k : ℕ) (x y : Fin k → ℤ),
    (∀ S : Finset (Fin k), S.card ≤ (∏ i ∈ S, (y i - x i)).natAbs.primeFactors.card) →
      ∃ a : ℤ, ∀ i, 1 < Int.gcd (a + x i) (a + y i) := by
  sorry

end OMA.S_mo_258016
