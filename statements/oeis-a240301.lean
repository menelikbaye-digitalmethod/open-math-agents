import Mathlib

namespace OMA.S_oeis_a240301

/-- The count in OEIS A240301 at its original index `n ≥ 2`.
The endpoint is the `n`-th prime and each ordered pair of earlier terms
represents one increasing three-term progression. -/
noncomputable def a (n : ℕ) : ℕ :=
  let p := Nat.nth Nat.Prime (n - 1)
  let candidates := Finset.Icc 1 (p - 1)
  ((candidates ×ˢ candidates).filter fun q =>
    q.1 < q.2 ∧ 2 * q.2 = q.1 + p ∧ (q.1 = 1 ∨ q.1.Prime) ∧ (q.2 = 1 ∨ q.2.Prime)).card

/-- Every positive integer is attained a positive, finite number of times. -/
theorem main : ∀ k : ℕ, 0 < k →
    let indices := {n : ℕ | 2 ≤ n ∧ a n = k}
    indices.Nonempty ∧ indices.Finite := by
  sorry

end OMA.S_oeis_a240301
