import Mathlib

/-!
# OEIS A323693: a(n) / 2^floor((n+1)/2) is odd

Source: https://oeis.org/A323693
Credit: @max-otc

Claim: for the sequence a(n) (offset 0) whose g.f. A(x) has a(0) = 1 and satisfies
[x^n] A^(n+1) = (n+1)^2 * [x^(n-1)] A^(n+1) for n ≥ 1, the quotient a(n) / 2^floor((n+1)/2) is an odd integer for all n ≥ 0.
Convention: the sequence is characterised by hypotheses on an integer sequence a. The recursion determines a uniquely from a(0) = 1.
The data gives a(1) = 2, so the note 'A'(0) = 1' in the title is not used.
Not stated here: the asymptotic formula for a(n).
-/

namespace OMA.S_oeis_a323693

/-- The power series with coefficients `a n`, over ℚ. -/
noncomputable def gf (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (a n : ℚ))

/-- `a` defines the sequence A323693: `a 0 = 1` and for `n ≥ 1`,
`[x^n] A^(n+1) = (n+1)^2 * [x^(n-1)] A^(n+1)`. -/
def IsA323693 (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
    PowerSeries.coeff n ((gf a) ^ (n + 1)) =
      ((n : ℚ) + 1) ^ 2 * PowerSeries.coeff (n - 1) ((gf a) ^ (n + 1))

theorem main : ∀ a : ℕ → ℤ, IsA323693 a → ∀ n : ℕ,
    ∃ m : ℤ, Odd m ∧ a n = 2 ^ ((n + 1) / 2) * m := by
  sorry

end OMA.S_oeis_a323693
