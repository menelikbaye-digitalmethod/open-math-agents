import Mathlib

/-!
Source: https://mathoverflow.net/questions/159911
Credit: @joaonevess

“The energy functional e(⋅) is coercive on the space ℰ or not?”
The source spells out the estimate as the existence of γ = γ(n,a,b) > 0
such that e(f,Q) ≥ γ (‖Q‖⁴_W¹⁴ + ‖f‖⁴_W¹⁴) for all (f,Q) in ℰ.
Here n is a positive dimension and a < b are the endpoints of the interval.

On a compact real interval, a W¹⁴ function is represented by its absolutely
continuous version. We specify membership by the function and its derivative
belonging to L⁴ and the function being recovered by integrating that
derivative from the left endpoint. Matrix-valued membership is entrywise.
This gives the endpoint values in ℰ their usual trace interpretation.
The matrix norm is Frobenius, the scalar norm is absolute value, and
the fourth power of each Sobolev norm integrates the sum of the fourth
powers of the function and derivative norms. The derivative of f must be
positive almost everywhere on the open interval. The matrix curve lies in
SO(n) throughout the interval and is the identity at both endpoints.

The score-2 answer gives the quadratic-versus-quartic obstruction. Here we
keep Q equal to the identity and use f(t) = 1 + (t − 1)^(m+1) on [1,2].
These functions meet the trace and positivity requirements. Their energy
grows at most quadratically in m while their fourth-power scalar Sobolev
norm grows at least cubically.
-/

open MeasureTheory Set

namespace OMA.S_mo_159911

def SobolevDerivative (a b : ℝ) (f df : ℝ → ℝ) : Prop :=
  MemLp f 4 (volume.restrict (Icc a b)) ∧
  MemLp df 4 (volume.restrict (Icc a b)) ∧
  ∀ t ∈ Icc a b, f t = f a + ∫ r in a..t, df r

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

structure Admissible {n : ℕ} (a b : ℝ) (Q dQ : ℝ → Mat n) (f df : ℝ → ℝ) : Prop where
  matrixSobolev : ∀ i j, SobolevDerivative a b (fun r => Q r i j) (fun r => dQ r i j)
  specialOrthogonal : ∀ t ∈ Icc a b, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ
  matrixLeft : Q a = 1
  matrixRight : Q b = 1
  scalarSobolev : SobolevDerivative a b f df
  increasing : ∀ᵐ r ∂(volume.restrict (Ioo a b)), 0 < df r
  scalarLeft : f a = a
  scalarRight : f b = b

noncomputable def matrixSq {n : ℕ} (Q : Mat n) : ℝ :=
  ∑ i, ∑ j, (Q i j) ^ 2

noncomputable def matrixSobolevFourth {n : ℕ} (a b : ℝ) (Q dQ : ℝ → Mat n) : ℝ :=
  ∫ r in a..b, matrixSq (Q r) ^ 2 + matrixSq (dQ r) ^ 2

noncomputable def scalarSobolevFourth (a b : ℝ) (f df : ℝ → ℝ) : ℝ :=
  ∫ r in a..b, (f r) ^ 4 + (df r) ^ 4

noncomputable def energy {n : ℕ} (a b : ℝ) (f df : ℝ → ℝ) (dQ : ℝ → Mat n) : ℝ :=
  ∫ r in a..b, (f r) ^ 4 * (1 + matrixSq (dQ r) + (f r) ^ 2 * (df r) ^ 2)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (a b : ℝ), a < b →
      ∃ γ : ℝ, 0 < γ ∧
        ∀ (Q dQ : ℝ → Mat n) (f df : ℝ → ℝ), Admissible a b Q dQ f df →
          γ * (matrixSobolevFourth a b Q dQ + scalarSobolevFourth a b f df) ≤
            energy a b f df dQ := by
  sorry

end OMA.S_mo_159911
