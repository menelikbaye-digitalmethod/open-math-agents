import Mathlib

/-!
# The guessed normalization of a random-walk quotient

Source: https://mathoverflow.net/questions/365050
Credit: @matteson

This states the author's explicit guess for `a_n`, with the positive limiting
constant required in (1). It does not replace that guess by an arbitrary
normalizing sequence. The parameters are positive, as intended by the source's
parenthetical conclusion `lambda1 > 1` and its strong-law assertion.

The sample space at time n consists of all n-tuples of independent fair binary
increments. Each path has probability 2^(-n). The same path is used in every
prefix product, so the dependence between the numerator and denominator is
retained. A true increment multiplies by lambda0 and a false increment by
lambda1. Thus `wealth a b w k`, for k <= n, is exactly
`a ^ S_k * b ^ (k - S_k)`, with S_0 = 0. The denominator sums k=0,...,n-1.

At n=0 the displayed quotient has zero denominator; Lean's totalized division
assigns it zero. This single value does not affect the asserted limit.
-/

namespace OMA.S_mo_365050

open scoped BigOperators

/-- The multiplicative walk on a finite binary increment path. -/
def wealth {n : ℕ} (a b : ℝ) (w : Fin n → Bool) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, if h : i < n then (if w ⟨i, h⟩ then a else b) else 1

/-- The fair-path expectation of the source's random quotient. -/
noncomputable def quotientExpectation (a b : ℝ) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool,
    wealth a b w n / (∑ k ∈ Finset.range n, wealth a b w k) ^ 2) /
    (2 : ℝ) ^ n

/-- The author's proposed normalizer, E[1/Y_n]. -/
noncomputable def guessedNormalizer (a b : ℝ) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Bool, 1 / wealth a b w n) / (2 : ℝ) ^ n

/-- The explicit normalization conjectured in the source. -/
theorem main :
    ∀ a b : ℝ, 0 < a → a < b → 1 < a * b →
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto
          (fun n : ℕ => quotientExpectation a b n / guessedNormalizer a b n)
          Filter.atTop (nhds c) := by
  sorry

end OMA.S_mo_365050
