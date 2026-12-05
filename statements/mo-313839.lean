import Mathlib
/-! # Floquet stochastic process
https://mathoverflow.net/questions/313839

Mild-solution formulation, in coordinates. `F t r` is the fundamental matrix from
`t-r` to `t`. The finite integral is the two-time covariance by the Wiener
isometry (deterministic initial state `x`). We show asymptotic cyclostationarity
at every lag, with rates for the mean and covariance. These moments determine
the finite-dimensional laws since the stochastic convolution is Gaussian. -/
namespace OMA.S_mo_313839
open MeasureTheory Set
 def gram {n : ℕ} (F : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t h r : ℝ) (i j : Fin n) : ℝ := ∑ k, F t r i k * F (t+h) (r+h) j k
 theorem main : ∀ (n : ℕ) (F : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (T C a : ℝ), 0 < T → 0 ≤ C → 0 < a → (∀ t r, F (t+T) r = F t r) → (∀ t i j, Continuous (fun r => F t r i j)) → (∀ t r, 0 ≤ r → ∀ i j, |F t r i j| ≤ C * Real.exp (-a*r)) → ∃ K : ℝ → ℝ → Fin n → Fin n → ℝ, (∀ t h, K (t+T) h = K t h) ∧ (∀ t h i j, 0 ≤ h → K t h i j = ∫ r in Ioi 0, gram F t h r i j) ∧ (∀ t h i j, 0 ≤ t → 0 ≤ h → |K t h i j - ∫ r in Ioc 0 t, gram F t h r i j| ≤ n * C^2 / a * Real.exp (-a*t)) ∧ (∀ (x : Fin n → ℝ) t i, 0 ≤ t → |∑ k, F t t i k * x k| ≤ (∑ k, C * |x k|) * Real.exp (-a*t)) := by sorry
end OMA.S_mo_313839
