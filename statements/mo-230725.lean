import Mathlib

/-!
# For a sufficiently large a, are there distinct (mod a) integers such that all powers up to the n-th are close modulo a?

Source: https://mathoverflow.net/questions/230725
Credit: @chalu72

The question (posed by Turbo): given `n ∈ ℕ`, is there an `a_n ∈ ℕ` such that for every `a > a_n`
there are two distinct integers `0 < b < c < a` such that `b ^ i mod a` and `c ^ i mod a` lie in the
open interval `(√a, √a · log a)` for every `i ∈ {1, ..., n}`?

`main` is the affirmative answer, for every `n`. Here `mod` is the least nonnegative residue and
`log` is the natural logarithm. The second part of the question (the minimum such `a_n`) asks for
a value the source does not conjecture, and is not stated.

The only answer on the page (Seva, 2016) is a heuristic: the expected number of suitable `b` is of
order `a ^ (1 - n / 2) * (log a) ^ n`, so for `n ≥ 3` the answer is plausibly negative; no proof is
given. A comment (GH from MO) observes that `n = 2` is fine.
-/

namespace OMA.S_mo_230725

/-- The least nonnegative residue of `x` modulo `a` lies in the open interval `(√a, √a · log a)`. -/
def InWindow (a x : ℕ) : Prop :=
  Real.sqrt (a : ℝ) < ((x % a : ℕ) : ℝ) ∧
    ((x % a : ℕ) : ℝ) < Real.sqrt (a : ℝ) * Real.log (a : ℝ)

theorem main :
    ∀ n : ℕ, ∃ a₀ : ℕ, ∀ a : ℕ, a₀ < a →
      ∃ b c : ℕ, 0 < b ∧ b < c ∧ c < a ∧
        ∀ i ∈ Finset.Icc 1 n, InWindow a (b ^ i) ∧ InWindow a (c ^ i) := by
  sorry

end OMA.S_mo_230725
