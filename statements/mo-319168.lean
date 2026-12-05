import Mathlib

/-!
# Distributions of "sequential" binomials

Source: https://mathoverflow.net/questions/319168
Credit: @marcusbuffett
-/

namespace OMA.S_mo_319168

open scoped BigOperators

/-- Give each of the `n` items an independent, uniform binary address.
Splitting an occupied node by the next bit has the stipulated binomial
law. The height exceeds `d` precisely when some length-`d` address is
shared by more than `k` items. Dividing the cardinal bound below by
`(2^d)^n` gives a tail probability bound. -/
theorem main : ∀ n k d : ℕ, k < n →
    Nat.card {a : Fin n → Fin d → Bool // ∃ w : Fin d → Bool,
      k < ((Finset.univ : Finset (Fin n)).filter fun i => a i = w).card} ≤
    (2 ^ d) * n.choose (k + 1) * (2 ^ d) ^ (n - (k + 1)) := by
  sorry

end OMA.S_mo_319168
