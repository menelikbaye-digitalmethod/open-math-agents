import Mathlib

/-!
# Generalized exponential-integral series for the Casimir energy

Source: https://mathoverflow.net/questions/476907/can-this-casimir-effect-integral-be-reduced-to-a-special-function
Credit: @parton69

The question asks for a special-function representation of the displayed energy
for every L>0 and 0<phi<pi. `logKernel` is the stated principal complex logarithm.
The representation uses the generalized exponential integral of integer order
with positive real argument, as defined in DLMF 8.19.3.

The first cutoff bounds the error after N Fourier terms uniformly in the source
parameters. The second cutoff bounds the error in each coefficient's series.
The theorem also checks integrability and absolute convergence of the outer series.
-/

open Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_476907

noncomputable def beta (x : ℝ) : ℝ := x - Real.sqrt (1+x^2)

noncomputable def logKernel (φ L x : ℝ) : ℂ :=
  Complex.log (1 + (beta x:ℂ)^2 * Complex.exp (Complex.I*(φ:ℂ)-((2*x*L:ℝ):ℂ)))

noncomputable def energy (φ L : ℝ) : ℝ :=
  -(∫ x in Ioi (0:ℝ), logKernel φ L x).re / Real.pi

/-- The generalized exponential integral E_m(z), DLMF 8.19.3. -/
noncomputable def expIntegral (m : ℕ) (z : ℝ) : ℝ :=
  ∫ x in Ioi (1:ℝ), Real.exp (-z*x) * (x^m)⁻¹

noncomputable def coefficientSummand (k : ℕ) (L : ℝ) (j : ℕ) : ℝ :=
  (((k:ℝ)*L)^j/(j.factorial:ℝ)) *
    (expIntegral (2*k+j) (k*L) + expIntegral (2*k+j+2) (k*L))

noncomputable def coefficient (k : ℕ) (L : ℝ) : ℝ :=
  (1/2) * ∑' j, coefficientSummand k L j

noncomputable def phaseFactor (φ : ℝ) : ℂ := Complex.exp (Complex.I*(φ:ℂ))

noncomputable def spectralTerm (φ L : ℝ) (n : ℕ) : ℝ :=
  ((-phaseFactor φ)^(n+1)/(n+1:ℂ)).re * coefficient (n+1) L

/-- The order-N partial sum of the series for the Casimir energy. -/
noncomputable def truncation (φ L : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, spectralTerm φ L n) / Real.pi

noncomputable def coefficientTruncation (k : ℕ) (L : ℝ) (J : ℕ) : ℝ :=
  (1/2) * ∑ j ∈ Finset.range J, coefficientSummand k L j

noncomputable def coefficientError (k : ℕ) (L : ℝ) (J : ℕ) : ℝ :=
  let z := (k:ℝ)*L
  Real.exp (-z)/(k:ℝ) * (z^J/(J.factorial:ℝ)) / (1 - z/(J+1))

theorem main : ∀ (φ L : ℝ) (hL : 0 < L) (_hφ : 0 < φ) (_hφ' : φ < Real.pi),
    IntegrableOn (logKernel φ L) (Ioi (0:ℝ)) ∧ Summable (spectralTerm φ L) ∧
      energy φ L = (∑' n, spectralTerm φ L n)/Real.pi ∧
      (∀ N : ℕ, 0 < N → |energy φ L - truncation φ L N| ≤ 1/(Real.pi*N)) ∧
      ∀ k J : ℕ, 0 < k → (k:ℝ)*L < (J:ℝ)+1 →
        coefficientTruncation k L J ≤ coefficient k L ∧
          coefficient k L ≤ coefficientTruncation k L J + coefficientError k L J := by
  sorry

end OMA.S_mo_476907
