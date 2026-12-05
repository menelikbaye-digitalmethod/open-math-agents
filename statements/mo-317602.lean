import Mathlib

/-!
# MathOverflow 317602

Source: https://mathoverflow.net/questions/317602

The question asks for the best bound depending only on sigma and the dimension
for the second Wasserstein distance from an equal-weight Gaussian mixture
to the equal-weight discrete distribution of its centers. The squared
bound is sigma squared times the dimension, attained for coincident centers.

Independent real Gaussian coordinates of variance sigma squared give the
isotropic noise. Drawing an independent uniform center index and adding
that noise gives the mixture, while drawing the center alone gives the
discrete measure. Squared Wasserstein distance is represented as the
infimum of the integrals of squared Euclidean distance over couplings.
For each positive number of components, the claimed best squared bound
is the greatest value as the indexed centers vary.

MathOverflow status: Steve's comment gave the coincident-center sharpness argument.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_317602

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def noiseVariance (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

noncomputable def noise (d : ℕ) (σ : ℝ) : Measure (E d) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 (noiseVariance σ)).map (WithLp.toLp 2)

noncomputable def centerIndex (k : ℕ) : Measure (Fin k) :=
  uniformOn Set.univ

noncomputable def mixture {d k : ℕ} (σ : ℝ) (θ : Fin k → E d) : Measure (E d) :=
  ((noise d σ).prod (centerIndex k)).map (fun p => p.1 + θ p.2)

noncomputable def centers {d k : ℕ} (θ : Fin k → E d) : Measure (E d) :=
  (centerIndex k).map θ

noncomputable def squaredDistance (d : ℕ) (p : E d × E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖p.1 - p.2‖ ^ 2)

noncomputable def transportSquare {d : ℕ} (P Q : Measure (E d)) : ℝ≥0∞ :=
  sInf {c | ∃ γ : Measure (E d × E d), γ.map Prod.fst = P ∧ γ.map Prod.snd = Q ∧
    c = ∫⁻ p, squaredDistance d p ∂γ}

theorem main : ∀ (d k : ℕ), 0 < d → 0 < k → ∀ (σ : ℝ), 0 < σ →
    IsGreatest (Set.range fun θ : Fin k → E d => transportSquare (mixture σ θ) (centers θ))
      (ENNReal.ofReal (σ ^ 2 * d)) := by
  sorry

end OMA.S_mo_317602
