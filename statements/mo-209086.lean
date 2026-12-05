import Mathlib

/-!
# Fixed-variance asymptotics of the Gaussian hyperbolic Vandermonde integral

Source: https://mathoverflow.net/questions/209086
Credit: @strickvl

Fourier coefficients of the logarithm of a positive even symbol determine
both the exponential factor per variable and the constant prefactor. Values
assigned to the symbol at the endpoints do not affect these integrals.
-/

namespace OMA.S_mo_209086

open MeasureTheory

noncomputable def integralValue (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, Real.exp (-(∑ i, (x i)^2)) *
    ∏ i, ∏ j ∈ Finset.Ioi i, Real.sinh |x i-x j|

noncomputable def symbol (t : ℝ) : ℝ :=
  2 * Real.tan (t/2) * ∑' k : ℤ,
    let u := t + 2*Real.pi*k
    Real.exp (-u^2/2) / u

noncomputable def ell (k : ℕ) : ℝ :=
  (∫ t in (0:ℝ)..Real.pi, Real.log (symbol t) * Real.cos (k*t)) / Real.pi

noncomputable def prefactor : ℝ :=
  Real.exp ((∑' j : ℕ, ell (2*j+1)) +
    (∑' k : ℕ, (k : ℝ) * (ell k)^2) / 2)

noncomputable def prediction (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / 2^(n.choose 2) * (Real.sqrt Real.pi)^n *
    Real.exp ((((n : ℝ)^3-n)/12) + n * ell 0 / 2) * prefactor

theorem main : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
    ∀ n : ℕ, 1 ≤ n → |integralValue n / prediction n - 1| ≤ C * r^n := by
  sorry

end OMA.S_mo_209086
