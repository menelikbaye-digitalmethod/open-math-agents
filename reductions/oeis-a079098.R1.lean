import OMAStatements.S_oeis_a079098

/-!
# OEIS A079098: an integer core for the square-root gap

The statement is Andrica's inequality `√p(i+1) - √p(i) < 1` for the `i`-th prime `p(i)`. `H2` is the
integer core: `(p(i+1) - p(i) - 1)^2 < 4 p(i)`. `H1` is the bridge: with `a = p(i) < b = p(i+1)`,
`(b - a - 1)^2 < 4a` gives `b - a - 1 < 2√a`, hence `b < (1 + √a)^2` and `√b - √a < 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a079098_R1

open OMA.S_oeis_a079098

/-- Integer core: `(p(i+1) - p(i) - 1)^2 < 4 p(i)` for `i ≥ 1`. -/
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → (prime (i + 1) - prime i - 1) ^ 2 < 4 * prime i

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ i : ℕ, 1 ≤ i → (prime (i + 1) - prime i - 1) ^ 2 < 4 * prime i) →
  ∀ i : ℕ, 1 ≤ i →
    Real.sqrt (prime (i + 1) : ℝ) - Real.sqrt (prime i : ℝ) < 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a079098.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a079098_R1
