import Mathlib

/-!
https://mathoverflow.net/questions/324016

Estimate the Gromov–Wasserstein distance between unit spheres with
geodesic distance and uniform surface probability. A sphere of dimension d
is in Euclidean space of dimension d+1. Uniformity is invariance under
every orthogonal transformation, and the angle between unit vectors is
their geodesic distance. The infimum is over joint probability measures
with the two given marginals and uses the factor of one half in the question.
The bounds apply to every finite exponent p at least one.
Steve reported numerical experiments on MathOverflow without proving bounds.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_324016

open MeasureTheory Metric
open scoped RealInnerProductSpace

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Sphere (d : ℕ) := sphere (0 : Ambient d) 1

noncomputable def rotate {d : ℕ} (U : Ambient d ≃ₗᵢ[ℝ] Ambient d) (x : Sphere d) : Sphere d :=
  ⟨U x, by simpa only [mem_sphere_zero_iff_norm, U.norm_map] using x.property⟩

def Uniform {d : ℕ} (μ : Measure (Sphere d)) : Prop := IsProbabilityMeasure μ ∧
  ∀ U : Ambient d ≃ₗᵢ[ℝ] Ambient d, MeasurePreserving (rotate U) μ μ

noncomputable def angle {d : ℕ} (x y : Sphere d) : ℝ :=
  Real.arccos (inner ℝ (x : Ambient d) (y : Ambient d))

def Coupling {m n : ℕ} (μ : Measure (Sphere m)) (ν : Measure (Sphere n))
    (γ : Measure (Sphere m × Sphere n)) : Prop := IsProbabilityMeasure γ ∧
  MeasurePreserving Prod.fst γ μ ∧ MeasurePreserving Prod.snd γ ν

noncomputable def distortion {m n : ℕ} (p : ℝ) (γ : Measure (Sphere m × Sphere n)) : ℝ :=
  (∫ w : (Sphere m × Sphere n) × (Sphere m × Sphere n),
    |angle w.1.1 w.2.1 - angle w.1.2 w.2.2| ^ p ∂γ.prod γ) ^ p⁻¹

noncomputable def gw {m n : ℕ} (p : ℝ) (μ : Measure (Sphere m)) (ν : Measure (Sphere n)) : ℝ :=
  sInf {v : ℝ | ∃ γ, Coupling μ ν γ ∧ v = distortion p γ / 2}

open scoped NNReal

theorem main : ∀ (m n : ℕ) (μ : Measure (Sphere m)) (ν : Measure (Sphere n)),
    Uniform μ → Uniform ν → ∀ p : ℝ≥0, 1 ≤ p →
    |1/((m:ℝ)+1)-1/((n:ℝ)+1)|/4 ≤ gw p μ ν ∧
    gw p μ ν ≤ Real.pi/2 *
      ((Real.sqrt (1/((m:ℝ)+1))+Real.sqrt (1/((n:ℝ)+1)))/2)^((p:ℝ)⁻¹) := by
  sorry

end OMA.S_mo_324016
