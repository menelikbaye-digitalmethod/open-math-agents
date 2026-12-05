import OMAStatements.S_oeis_a127441

/-!
# OEIS A127441: an integer core without the square root

The statement asks, for `n > 116`, for a prime `p` with `n < p ≤ n + √n`. `H2` is the integer core:
`n < p` and `(p - n)^2 ≤ n`. `H1` is the bridge: `(p - n)^2 ≤ n` gives `p - n ≤ √n`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a127441_R1

open OMA.S_oeis_a127441

/-- Integer core: a prime `p` with `n < p` and `(p - n)^2 ≤ n`, for `n > 116`. -/
def H2 : Prop :=
  ∀ n : ℕ, 116 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ n : ℕ, 116 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 2 ≤ n) →
  ∀ n : ℕ, 116 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127441.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a127441_R1
