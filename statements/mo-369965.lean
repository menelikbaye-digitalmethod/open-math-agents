import Mathlib

/-!
# Minimizing expected travel distance in sequential leaf sweeping

Source: https://mathoverflow.net/questions/369965
Credit: @jaredwilder

READING CHOICES:
- This is the second of the two objectives explicitly asked about in the source,
  namely the expected sum of travel distances before and after every leaf appears.
- The first objective, expected time to finish, is different and is not claimed solved here.
- The general courtyard is a pseudometric space; the source's compact D⊆ℝ²
  is a special case of the stronger statement.
- We allow any probability measure on the sample space, including the source's
  independent leaf positions. Independence is unnecessary for the distance objective.
- The random sequence X contains X_0 at the initial position and X_i at the successive leaves.
- The cleaner chooses any waiting-stage position Y_i within radius v*t of X_(i-1).
- The sum of distances d(X_(i-1),Y_i) + d(Y_i,X_i) is minimized by Y_i = X_(i-1)
  pathwise, hence for expectation, without requiring advance knowledge of future leaves.
- The expectation is written as an ENNReal Lebesgue integral to avoid silently assuming
  integrability; on the compact D of the source the expected distance is finite.
- Strict positivity of waiting time and speed is included exactly as requested.
- No claim is made that staying put minimizes the other, expected-time objective.
-/

namespace OMA.S_mo_369965

variable {D Ω : Type*} [PseudoMetricSpace D]

def totalDirectDistance (n : ℕ) (X : Fin (n + 1) → Ω → D) (ω : Ω) : ℝ :=
  ∑ i : Fin n, dist (X (Fin.castSucc i) ω) (X (Fin.succ i) ω)

def totalDetourDistance (n : ℕ)
    (X : Fin (n + 1) → Ω → D) (Y : Fin n → Ω → D) (ω : Ω) : ℝ :=
  ∑ i : Fin n,
    (dist (X (Fin.castSucc i) ω) (Y i ω) +
      dist (Y i ω) (X (Fin.succ i) ω))

/-- The exact stochastic optimization of the second objective in the question:
not moving in the waiting period attains the global minimum for any distribution. -/
theorem main :
    ∀ (D : Type) [PseudoMetricSpace D]
      (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (n : ℕ) (X : Fin (n + 1) → Ω → D)
      (v t : ℝ), 0 < v → 0 < t →
    (∀ Y : Fin n → Ω → D,
      (∀ i ω, dist (X (Fin.castSucc i) ω) (Y i ω) ≤ v * t) →
      (∫⁻ ω, ENNReal.ofReal (totalDirectDistance n X ω) ∂μ) ≤
        (∫⁻ ω, ENNReal.ofReal (totalDetourDistance n X Y ω) ∂μ)) ∧
    (∃ Y : Fin n → Ω → D,
      (∀ i ω, dist (X (Fin.castSucc i) ω) (Y i ω) ≤ v * t) ∧
      (∫⁻ ω, ENNReal.ofReal (totalDetourDistance n X Y ω) ∂μ) =
        (∫⁻ ω, ENNReal.ofReal (totalDirectDistance n X ω) ∂μ)) := by
  sorry

end OMA.S_mo_369965
