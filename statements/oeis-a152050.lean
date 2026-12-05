import Mathlib

/-!
# OEIS A152050: lower twin primes completing prime sums

Source: https://oeis.org/A152050 (OEIS Foundation, CC BY-SA 4.0).

Entry A152050 is defined as the smallest lower twin prime `tp` such that `p + tp + 1`
is prime, where `p` ranges over the primes. Its comment states the conjecture:
for all primes `p ≤ n` there is always a lower twin prime `L < n` such that
`p + L + 1` is prime.

Formalization notes:
* A lower twin prime `L` means that both `L` and `L + 2` are prime.
* The universal quantification over `n` is implicit in the source comment and is needed for
  the bounds `p ≤ n` and `L < n` to be meaningful.
-/

namespace OMA.S_oeis_a152050

/-- Every prime `p ≤ n` can be completed by a lower twin prime `L < n` so that
`p + L + 1` is prime. -/
theorem main :
    ∀ n p : ℕ, p.Prime → p ≤ n →
      ∃ L : ℕ, L < n ∧ L.Prime ∧ (L + 2).Prime ∧ (p + L + 1).Prime := by
  sorry

end OMA.S_oeis_a152050
