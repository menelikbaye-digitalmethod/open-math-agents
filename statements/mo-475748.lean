import Mathlib

/-!
# Bounding the norm of a sum of fourth-order Gaussian vectors

Source: https://mathoverflow.net/questions/475748
Credit: @cyanseek

The eigenvalues are variances in decreasing order. Independent standard normal
coordinates, multiplied by their standard deviations, give independent samples
with the required diagonal covariance, including singular covariance matrices.
In `boundAt n k`, the sample size is `n+1` and the dimension is `k+1`.
The first assertion is the proposed uniform probability bound. The second is
the update allowing constants and an asymptotic threshold for each fixed
upper bound on the dimension/sample-size ratio.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Matrix.Norms.L2Operator

namespace OMA.S_mo_475748

noncomputable abbrev standard (n k : ℕ) :=
  Measure.pi (fun _ : Fin n × Fin k => gaussianReal 0 1)

noncomputable def samples {n k : ℕ} (v : Fin k → ℝ≥0) (z : Fin n × Fin k → ℝ) :
    Fin n → Fin k → ℝ := fun i j => Real.sqrt (v j : ℝ) * z (i,j)

noncomputable def weightedGram {n k : ℕ} (a : Fin n → Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  ∑ i, (∑ j, (a i j)^2) • vecMulVec (a i) (a i)

def boundAt (n k : ℕ) (C p : ℝ) : Prop :=
  ∀ v : Fin (k+1) → ℝ≥0, Antitone v →
    ENNReal.ofReal p ≤ standard (n+1) (k+1)
      {z | ‖weightedGram (samples v z)‖ ≤ C * (n+1 : ℝ) * (v 0 : ℝ)}

theorem main :
    (∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ n k : ℕ, boundAt n k C p) ∧
    (∀ K : ℝ, 0 < K → ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n+1 → (k+1 : ℝ) ≤ K * (n+1 : ℝ) → boundAt n k C p) := by
  sorry

end OMA.S_mo_475748
