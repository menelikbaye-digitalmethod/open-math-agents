import Mathlib

/-!
# Small angles between two independent centered lattice walks

Source: https://mathoverflow.net/questions/457525 (Keivan Karai)

The two walks start at the origin and use the same finitely supported centered
increment law. The source's angle is defined when both endpoints are nonzero.
The law concentrated at zero has no such endpoints, so the statement requires
positive probability of a nonzero increment. The running minimum is below a
threshold exactly when some eligible time up to the horizon has angle below it.
-/

namespace OMA.S_mo_457525

open MeasureTheory ProbabilityTheory

/-- The position after the first n increments of the indicated walk. -/
def position {Ω : Type*} {d : ℕ} (X : Bool × ℕ → Ω → Fin d → ℤ)
    (walk : Bool) (ω : Ω) (n : ℕ) : Fin d → ℤ :=
  ∑ j ∈ Finset.range n, X (walk, j) ω

def dot {d : ℕ} (u v : Fin d → ℤ) : ℝ :=
  ∑ i, (u i : ℝ) * (v i : ℝ)

/-- The angle between the unoriented lines through two nonzero lattice vectors. -/
noncomputable def acuteAngle {d : ℕ} (u v : Fin d → ℤ) : ℝ :=
  Real.arccos (|dot u v| / (Real.sqrt (dot u u) * Real.sqrt (dot v v)))

/-- An explicit rate tending to zero for each positive dimension. -/
noncomputable def angleRate (d N : ℕ) : ℝ :=
  (Real.log ((N : ℝ) + 2)) ^ (-(1 : ℝ) / (2 * (d : ℝ)))

theorem main :
    ∀ (d : ℕ), 0 < d →
    ∀ (ν : Measure (Fin d → ℤ)) [IsProbabilityMeasure ν],
      (∃ s : Finset (Fin d → ℤ), ν (s : Set (Fin d → ℤ))ᶜ = 0) →
      (∀ i : Fin d, ∫ z, (z i : ℝ) ∂ν = 0) →
      0 < ν {z | z ≠ 0} →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Bool × ℕ → Ω → Fin d → ℤ),
      (∀ t, HasLaw (X t) ν μ) → iIndepFun X μ →
      ∀ᵐ ω ∂μ, ∀ M : ℕ, ∃ N : ℕ, M < N ∧ ∃ n : ℕ, 0 < n ∧ n ≤ N ∧
        position X false ω n ≠ 0 ∧ position X true ω n ≠ 0 ∧
        acuteAngle (position X false ω n) (position X true ω n) < angleRate d N := by
  sorry

end OMA.S_mo_457525
