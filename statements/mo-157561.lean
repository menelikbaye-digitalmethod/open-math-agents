import Mathlib

/-!
At clipping level one, the two observations (1,1) and (1,-1) have identity
empirical clipped second moment. No positive definite covariance in dimension two
maps to this matrix: a centered Gaussian has clipped marginal second moment
strictly below one.

Source: https://mathoverflow.net/questions/157561
-/

namespace OMA.S_mo_157561

open MeasureTheory ProbabilityTheory

def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

noncomputable def sample (v : Fin 2 → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (∑ k, clip (v k i) * clip (v k j)) / 2

noncomputable def gamma (S : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ x, clip (x i) * clip (x j) ∂multivariateGaussian 0 S

theorem main : ∃ v : Fin 2 → Fin 2 → ℝ, sample v = 1 ∧ (sample v).PosDef ∧
    ∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef → gamma S ≠ sample v := by sorry

end OMA.S_mo_157561
