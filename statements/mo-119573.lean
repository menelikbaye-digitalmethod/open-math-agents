import Mathlib

/-!
# MO 119573: Distinct prime multiples on an interval

Source: https://mathoverflow.net/questions/119573
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The post quotes the question of Erdős and Pomerance (Matching the natural numbers up to n with
distinct multiples in another interval, 1980): is there a large constant `c` so that in any
interval of length `cn` there are `π(n) - π(n/2)` distinct multiples of the primes in
`(n/2, n]` (there need not be a matching)? That is, one multiple for each such prime, all
distinct. We state the affirmative answer.

Conventions:
* Intervals are sets of positive integers `{m : x < m ≤ x + c n}` with `x ∈ ℕ`; the constant `c`
  is taken to be a natural number (if some `c` works, so does every larger one, because a longer
  interval contains a shorter one).
* Distinct multiples of the primes in `(n/2, n]` means an injective choice `f p` for every prime
  `p` with `n < 2p ≤ 2n`, where `p ∣ f p` and `f p` lies in the interval. The number of such
  primes is `π(n) - π(n/2)`.
* The statement is for all `n ≥ 1` and every interval of length `c n`.
-/

namespace OMA.S_mo_119573

/-- The primes in `(n/2, n]`. -/
def Pr (n : ℕ) : Set ℕ := {p | p.Prime ∧ n < 2 * p ∧ p ≤ n}

/-- There is a constant `c` such that every interval of length `c n` contains distinct multiples
of all the primes in `(n/2, n]`. -/
theorem main : ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ,
    ∃ f : ℕ → ℕ, Set.InjOn f (Pr n) ∧
      ∀ p ∈ Pr n, p ∣ f p ∧ x < f p ∧ f p ≤ x + c * n := by
  sorry

end OMA.S_mo_119573
