import OMAStatements.S_oeis_a344845

/-!
# OEIS A344845: an integer core without the square root

The statement says `√(3/4) · m(n) < a(n)`. `H2` is the integer core `3 m(n)^2 < 4 a(n)^2`. `H1` is the
bridge: `3 m^2 < 4 a^2` gives `(√(3/4) · m)^2 = (3/4) m^2 < a^2`, and both sides are nonnegative,
so `√(3/4) · m < a`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a344845_R1

open OMA.S_oeis_a344845

/-- Integer core: `3 m(n)^2 < 4 a(n)^2` for `n ≥ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 * m n ^ 2 < 4 * a n ^ 2

/-- Bridge: the squared integer inequality gives the square-root inequality. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → 3 * m n ^ 2 < 4 * a n ^ 2) →
  ∀ n : ℕ, 1 ≤ n → Real.sqrt (3 / 4) * (m n : ℝ) < (a n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344845.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a344845_R1
