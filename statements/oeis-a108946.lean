import Mathlib

/-!
# Creighton Dement's four A108946 identities

The three sequences are defined by the ordinary generating functions
published independently in their OEIS entries. A108946 and A076139 have
offset zero. A011943 has offset one, so its generating-function constant
term gives its first indexed term.

Sources: https://oeis.org/A108946, https://oeis.org/A076139,
and https://oeis.org/A011943.
-/

namespace OMA.S_oeis_a108946
open PowerSeries

noncomputable def signedSeries : PowerSeries ℚ :=
  (X^2+X+1)*((1-X)*(X+1)*(X^2+4*X+1))⁻¹

noncomputable def triangularSeries : PowerSeries ℚ :=
  X*((1-X)*(1-14*X+X^2))⁻¹

noncomputable def deviationSeries : PowerSeries ℚ :=
  (1-7*X)*(1-14*X+X^2)⁻¹

noncomputable def a (n : ℕ) := coeff n signedSeries
noncomputable def triangular (n : ℕ) := coeff n triangularSeries
noncomputable def deviation (n : ℕ) := coeff (n-1) deviationSeries

noncomputable def c (n : ℕ) := a n-4*a (n+1)-a (n+2)
noncomputable def d (n : ℕ) := -a n-4*a (n+1)-a (n+2)

theorem main : ∀ n : ℕ,
    c (2*n)=24*triangular n ∧ c (2*n+1)= -deviation (n+1) ∧
    d (2*n)= -2 ∧ d (2*n+1)= -1 := by
  sorry

end OMA.S_oeis_a108946
