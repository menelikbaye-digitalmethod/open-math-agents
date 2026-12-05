import Mathlib

namespace OMA.S_mo_207376

/-- Negative answer to MathOverflow 207376:
On Omega = (0, 1) with the constant divergence-free and irrotational vector field v = 1,
for any p > 1, there is no functional Phi on smooth functions whose directional derivative
at any smooth u along any smooth compactly supported test function phi in C_c^infty((0, 1))
is the interval integral of (deriv u) * |deriv u|^(p - 2) * phi over [0, 1],
and whose two-parameter sections (s, t) |-> Phi (u + s * phi + t * psi) are C^2 at (0, 0). -/
theorem main :
    ∀ p : ℝ, 1 < p →
      ¬ ∃ Φ : (ℝ → ℝ) → ℝ,
        (∀ u φ : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) u →
          ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
          HasDerivAt (fun t : ℝ => Φ (fun x => u x + t * φ x))
            (∫ x in (0 : ℝ)..1, deriv u x * |deriv u x| ^ (p - 2) * φ x) 0) ∧
        (∀ u φ ψ : ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) u →
          ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 →
          ContDiff ℝ (⊤ : ℕ∞) ψ →
          HasCompactSupport ψ →
          tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
          ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Φ (fun x => u x + q.1 * φ x + q.2 * ψ x)) (0, 0)) := by
  sorry

end OMA.S_mo_207376
