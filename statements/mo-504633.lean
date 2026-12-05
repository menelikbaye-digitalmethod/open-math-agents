import Mathlib

/-!
# Fatten $K$, how much does it grow? Bounds/Asymptotics for $V_n(K \oplus B^n_r) - V_n(K)$

Source: https://mathoverflow.net/questions/504633

The volume increase is bounded using only the original volume, dimension,
inradius and circumradius. The bounds apply to any inscribed and
circumscribed balls, so in particular to the extremal radii.
-/

namespace OMA.S_mo_504633

open MeasureTheory Metric
open scoped Pointwise

theorem main :
    ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → Convex ℝ K →
      ∀ (c d : EuclideanSpace ℝ (Fin n)) (r ρ R : ℝ),
        0 ≤ r → 0 < ρ → 0 < R → closedBall c ρ ⊆ K → K ⊆ closedBall d R →
        let V := (volume K).toReal
        let W := (volume (K + closedBall 0 r)).toReal
        ((1 + r / R)^n - 1) * V ≤ W - V ∧
          W - V ≤ ((1 + r / ρ)^n - 1) * V := by
  sorry

end OMA.S_mo_504633
