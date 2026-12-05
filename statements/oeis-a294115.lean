import Mathlib

open PowerSeries

namespace OMA.S_oeis_a294115

/-- If R has coefficients L(n)/n!, this constructs the series with
coefficients L(n)/n and constant term zero. -/
noncomputable def weighted (R : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else ((n-1).factorial : ℚ) * coeff n R

noncomputable def output (R : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (PowerSeries.exp ℚ).subst (weighted R)

noncomputable def linear (a : ℚ) : ℚ⟦X⟧ := 1 + C a * X

/-- Conjecture C2 of A294115, stated after clearing the denominator.
R is the compositional inverse of log(G). -/
theorem main : ∀ (m : ℕ) (G R : ℚ⟦X⟧),
    G = 1 + X * G ^ m →
    constantCoeff R = 0 →
    (logOf G).subst R = X →
    output R * linear ((m : ℚ) - 1) = linear m := by
  sorry

end OMA.S_oeis_a294115
