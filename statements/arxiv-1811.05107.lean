import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

namespace OMA.S_arxiv_1811_05107

open PowerSeries

/-- Formal differentiation in the spectral coordinate z, coefficientwise in s. -/
noncomputable def spectralDerivative {K : Type} [CommRing K]
    (Y : PowerSeries (PowerSeries K)) : PowerSeries (PowerSeries K) :=
  mk (fun n => derivative K (coeff n Y))

/-- Do and Karev, Proposition 8, in the coordinates of its proof.
    Y is the transformed Euler derivative of the genus-zero one-point free energy.
    P includes the paper's input polynomial via its formal series expansion.
    The cut-and-join equation in these coordinates has its denominator cleared. -/
theorem main : ∀ {K : Type} [Field K] [CharZero K]
    (P : PowerSeries K) (Y : PowerSeries (PowerSeries K)),
    coeff 0 Y = P →
    derivative (PowerSeries K) Y -
        C (X * derivative K P) * (X * derivative (PowerSeries K) Y) =
      C X * ((Y - C P) * spectralDerivative Y) →
    Y = C P := by
  sorry

end OMA.S_arxiv_1811_05107
