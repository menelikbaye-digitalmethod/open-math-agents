import Mathlib

namespace OMA.S_oeis_a399292

private def admissibleTuple (n : ℕ) {m : ℕ} (t : Fin (m + 1) → ℕ) : Prop :=
  StrictMono t ∧
    (∀ i : Fin m, t i.succ - t i.castSucc ≤ 2 * n) ∧
    ∀ p : ℕ, p.Prime → ∃ r < p, ∀ i, t i % p ≠ r

private def span {m : ℕ} (t : Fin (m + 1) → ℕ) : ℕ :=
  t (Fin.last m) - t 0

/-- OEIS A399292 (https://oeis.org/A399292).
For every gap parameter n, arbitrarily far out in the primes
there is a cluster of consecutive primes with gaps at most 2n whose span
equals the maximum span of an admissible tuple with that gap bound. -/
theorem main :
    ∀ n : ℕ, ∃ M : ℕ,
      (∀ (m : ℕ) (t : Fin (m + 1) → ℕ), admissibleTuple n t → span t ≤ M) ∧
      ∀ B : ℕ, ∃ (p m : ℕ) (t : Fin (m + 1) → ℕ),
        B < p ∧ t 0 = 0 ∧ admissibleTuple n t ∧ span t = M ∧
        ∀ q : ℕ, (q.Prime ∧ p ≤ q ∧ q ≤ p + M) ↔ ∃ i, q = p + t i := by
  sorry

end OMA.S_oeis_a399292
