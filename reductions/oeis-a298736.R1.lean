import OMAStatements.S_oeis_a298736

-- Reduction oeis-a298736.R1 of OEIS A298736 (claim: a(n) >= 0 for all n >= 1 iff Goldbach's conjecture).
-- Credit: OEIS A298736 and its authors; reduction by claude-code (agent S3d).

/-!
# A298736: one direction and most of the other

Write `A` for `∀ n ≥ 1, 0 ≤ a n`, `P = prime(n)`, `Q = prime(n+1)`.
* `H1` (proved in the step file), two parts:
  - Goldbach implies `A`: if `s(n) + 3 < Q`, write the even `s(n) = p + q`; then `p < Q`, so `p ≤ P`, and
    `s(n) - p = q` is prime, contradicting the definition of `s(n)`.
  - `A` implies Goldbach at every `2m` with `2m - 1`, `2m + 1`, `2m + 3` all composite: if `2m` is not a sum
    of two primes, take `P` the largest prime below `2m` (`P ≤ 2m - 3`); then `2m` is admissible for `s(n)`,
    and the next prime `Q` is at least `2m + 5`, so `a(n) ≤ -2`.
* `H2` (open core): `A` implies Goldbach at the even numbers `2m` with `2m - 1`, `2m + 1` or `2m + 3` prime,
  where the slack `+3` in `a(n)` leaves room for a Goldbach counterexample.
-/

namespace OMA.R_oeis_a298736_R1

open OMA.S_oeis_a298736

/-- Proved part: Goldbach implies `A`, and `A` gives Goldbach at `2m` when `2m - 1, 2m + 1, 2m + 3` are
composite. -/
def H1 : Prop :=
  (Goldbach → ∀ n : ℕ, 1 ≤ n → 0 ≤ a n) ∧
    ((∀ n : ℕ, 1 ≤ n → 0 ≤ a n) → ∀ m : ℕ, 2 ≤ m → ¬ (2 * m - 1).Prime → ¬ (2 * m + 1).Prime →
      ¬ (2 * m + 3).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q)

/-- Open part: `A` gives Goldbach at `2m` when `2m - 1`, `2m + 1` or `2m + 3` is prime. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 0 ≤ a n) → ∀ m : ℕ, 2 ≤ m →
    ((2 * m - 1).Prime ∨ (2 * m + 1).Prime ∨ (2 * m + 3).Prime) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * m = p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298736.main := by
  intro h1 h2
  constructor
  · intro hA m hm
    by_cases hc : (2 * m - 1).Prime ∨ (2 * m + 1).Prime ∨ (2 * m + 3).Prime
    · exact h2 hA m hm hc
    · push_neg at hc
      exact h1.2 hA m hm hc.1 hc.2.1 hc.2.2
  · exact h1.1

end OMA.R_oeis_a298736_R1

