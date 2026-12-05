import Mathlib

/-!
# OEIS A178169: products of Collatz trajectories, sorted

Source: https://oeis.org/A178169
Credit: Sudharsan Rajendiran

A178169 lists, in increasing order, the numbers of A178168, where A178168(n) is the product of the
numbers in the Collatz (3x+1) trajectory of `n`, including `n` (and the final `1`). The entry
reports that at least the first 12332052 terms are distinct and conjectures that all terms are
distinct, i.e. that no two starting values have the same trajectory product. We state this as
injectivity of the trajectory product on positive integers.

Conventions: the Collatz map is `n ↦ n/2` for even `n` and `n ↦ 3n+1` for odd `n`; the trajectory of
`n` is `n, T(n), ..., T^[K](n) = 1` where `K` is the least `k` with `T^[k](n) = 1`. The product is
defined only when the trajectory reaches `1` (otherwise we put the junk value `0`), and the
statement assumes that both trajectories reach `1`, so it does not depend on the Collatz conjecture.
-/

namespace OMA.S_oeis_a178169

/-- The Collatz map. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- A178168(n): the product of the numbers in the Collatz trajectory of `n`, from `n` down to the
first `1` (junk value `0` if the trajectory never reaches `1`). -/
noncomputable def trajProd (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, collatz^[k] n = 1 then
      ∏ i ∈ Finset.range (Nat.find h + 1), collatz^[i] n
    else 0

theorem main :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (∃ k, collatz^[k] m = 1) → (∃ k, collatz^[k] n = 1) →
      trajProd m = trajProd n → m = n := by
  sorry

end OMA.S_oeis_a178169
