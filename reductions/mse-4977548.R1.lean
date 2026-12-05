import OMAStatements.S_mse_4977548

/-!
# Reduction mse-4977548.R1: a kernel-checked initial range, and the open rest

The claim: every nonzero integer `n` is `r s - p` with `r`, `s`, `p` prime.

* `H1`: the claim for `0 < |n| ≤ 300`. A finite computation, checked in the Lean kernel (primes
  `r, s` with `r s ≤ 314` and `p = r s - n` are found for each such `n`, all certified by trial
  division).
* `H2`: the claim for `|n| > 300`. This is the open part.

`main` combines the two ranges.
-/

-- Credit: @dogaozden

namespace OMA.R_mse_4977548_R1

/-- The initial range `0 < |n| ≤ 300`. -/
def H1 : Prop := ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ 300 →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ n = ((r * s : ℕ) : ℤ) - (p : ℤ)

/-- The open part: `|n| > 300`. -/
def H2 : Prop := ∀ n : ℤ, 300 < n.natAbs →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ n = ((r * s : ℕ) : ℤ) - (p : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mse_4977548.main := by
  intro h1 h2 n hn
  by_cases h : n.natAbs ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_mse_4977548_R1
