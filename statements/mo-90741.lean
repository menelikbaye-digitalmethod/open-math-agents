import Mathlib

/-!
# Inequality with Stirling's numbers of the second kind

Source: https://mathoverflow.net/questions/90741
Credit: @JeremyDevs

Question (MathOverflow 90741, 2012). Prove the inequality
`S(n,k-1) · S(n,k+1) ≤ (S(n,k))^2` for `n, k ∈ ℕ`, where `S(n,k)` is the Stirling number of the
second kind.

`main` states the inequality.

Conventions:
* `S(n,k)` is Mathlib's `Nat.stirlingSecond n k`.
* The inequality is stated for `k ≥ 1`, where `k - 1` is a natural number (for `k = 0` the term
  `S(n,-1)` is `0` and the inequality is trivial).
-/

namespace OMA.S_mo_90741

/-- The Stirling numbers of the second kind are log-concave in `k`:
`S(n,k-1) S(n,k+1) ≤ S(n,k)^2`. -/
theorem main : ∀ n k : ℕ, 1 ≤ k →
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) ≤ Nat.stirlingSecond n k ^ 2 := by
  sorry

end OMA.S_mo_90741
