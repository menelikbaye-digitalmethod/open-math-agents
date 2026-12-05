import Mathlib

/-!
# Sharp vanishing order of a determinant of analytic functions

Source: https://mathoverflow.net/questions/438520
-/

namespace OMA.S_mo_438520

open scoped BigOperators
open MvPolynomial

/-- Degree and polynomial multi-index for one row mode. -/
abbrev Mode (n : ℕ) := ℕ × (Fin n →₀ ℕ)

/-- The least sum of (L) degrees, using at most one copy of each mode.
At degree (d) the modes are the tuples of total degree (min(d,T)).
Degrees up to (L^2) suffice for this finite minimum. -/
noncomputable def bound (L n T : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ m : Fin L ↪ Mode n,
    (∀ i, (m i).1 ≤ L * L ∧ (m i).2.degree = min (m i).1 T) ∧
      b = ∑ i, (m i).1}

/-- The determinant of the values on the rays (zzeta_j). -/
noncomputable def rayDet {L n : ℕ}
    (p : Fin L → MvPolynomial (Fin n) ℂ) (φ : Fin L → ℂ → ℂ)
    (ζ : Fin L → Fin n → ℂ) (θ : Fin n → ℂ) (z : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin L =>
    eval (fun v => ζ j v * z) (p i) * φ i ((∑ v, θ v * ζ j v) * z)).det

/-- The bound holds for all the specified functions and is attained for each choice of sizes. -/
theorem main : ∀ (L n T : ℕ),
    (∀ (p : Fin L → MvPolynomial (Fin (n + 1)) ℂ) (φ : Fin L → ℂ → ℂ)
        (ζ : Fin L → Fin (n + 1) → ℂ) (θ : Fin (n + 1) → ℂ),
      (∀ i, (p i).totalDegree ≤ T) → (∀ i z, AnalyticAt ℂ (φ i) z) →
      (bound L (n + 1) T : ℕ∞) ≤ analyticOrderAt (rayDet p φ ζ θ) 0) ∧
    (∃ (p : Fin L → MvPolynomial (Fin (n + 1)) ℂ) (φ : Fin L → ℂ → ℂ)
        (ζ : Fin L → Fin (n + 1) → ℂ) (θ : Fin (n + 1) → ℂ),
      (∀ i, (p i).totalDegree ≤ T) ∧ (∀ i z, AnalyticAt ℂ (φ i) z) ∧
      analyticOrderAt (rayDet p φ ζ θ) 0 = (bound L (n + 1) T : ℕ∞)) := by sorry

end OMA.S_mo_438520
