import Mathlib

/-!
# A308194: Number of steps to reach 5 when iterating x -> A063655(x) starting at x=n.

Status: known result (conjectured by Ali Sada, Jun 13 2019; the entry notes that it is easy to show).

Source: https://oeis.org/A308194

A063655(n) is the smallest semiperimeter of an integral rectangle of area n, i.e. the least value of d + n/d
over the divisors d of n. The sequence (offset 5, data 0, 1, 3, 2, 2, 4, ...) counts the steps from n to 5; it is
well defined because of the claim of the comment, formalized in `main`: every number n >= 5 eventually reaches 5.
-/

namespace OMA.S_oeis_a308194

/-- A063655(n): the least d + n/d over the divisors d of n (0 for n = 0, which has no divisors). -/
def A063655 (n : ℕ) : ℕ :=
  if h : n.divisors.Nonempty then (n.divisors.image (fun d => d + n / d)).min' (h.image _) else 0

theorem main : ∀ n : ℕ, 5 ≤ n → ∃ k : ℕ, A063655^[k] n = 5 := by
  sorry

end OMA.S_oeis_a308194
