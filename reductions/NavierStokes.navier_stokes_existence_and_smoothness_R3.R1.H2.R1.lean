import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1
-- of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.
--
-- The target asks for a uniform sup bound on strong solutions over a finite
-- horizon. The parent file notes the classical exits: a uniform L3 bound
-- (Escauriaza, Seregin, Sverak 2003) or a uniform integrated-vorticity bound
-- (Beale, Kato, Majda 1984) would each suffice through classical criteria.
-- This reduction factors the target through the L3 exit: the first
-- hypothesis is the classical conditional-regularity implication, and the
-- second hypothesis is the leftover uniform L3 estimate, which carries the
-- open difficulty. Proving both closes the step.

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- Conditional regularity half: any strong solution in the target class that
additionally enjoys a uniform L3 bound on velocities over the horizon is
uniformly bounded in sup norm. This is the classical Escauriaza, Seregin and
Sverak direction, stated here as the tractable half of the split. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

/-- Uniform-estimate half: every strong solution in the target class has its
L3 norms bounded by one constant across the whole horizon. This is the
analytical core that stays open; together with the conditional-regularity
half it yields the target. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H2 := by
  intro h1 h2 u₀ hu T hT v p hP
  exact h1 u₀ hu T hT v p hP (h2 u₀ hu T hT v p hP)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1
