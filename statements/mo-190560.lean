import Mathlib

open MeasureTheory Set Filter
open scoped Convolution Topology

/-!
MathOverflow 190560 asks for an integral of `log(1+a*x)` times the Meijer-Nørlund
function at `exp(-x)`. For real ordered pairs `0 < b_j < a_j`, the standard positive
beta-convolution form on the log scale represents this `G` without normalization.
Each Lean parameter pair is `(b_j, a_j-b_j)`. Its Laplace transform is the product
of the ratios `Gamma(b_j+s)/Gamma(a_j+s)`. See https://mathoverflow.net/questions/190560/
and Karp–Prilepkina, https://arxiv.org/abs/1912.11266, for the Mellin transform model.
-/

namespace OMA.S_mo_190560

/-- The factor on the log scale for the beta pair `(b,a-b)`. -/
noncomputable def logBeta (p : ℝ × ℝ) (x : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun t =>
    Real.exp (-p.1 * t) * (1 - Real.exp (-t)) ^ (p.2 - 1) / Real.Gamma p.2) x

noncomputable def ratio (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.Gamma (p.1+s) / Real.Gamma (p.1+p.2+s)

noncomputable def convolve (f g : ℝ → ℝ) : ℝ → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ] g

/-- Positive beta convolution for the Meijer-Nørlund function on the log scale. -/
noncomputable def logDensity : (ℝ × ℝ) → List (ℝ × ℝ) → ℝ → ℝ
  | p, [] => logBeta p
  | p, q :: qs => convolve (logBeta p) (logDensity q qs)

noncomputable def gammaProduct (s : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  ((p :: ps).map (ratio s)).prod

/-- The Frullani transform of the logarithmic integral, with evaluations of the
Laplace transform reduced to products of gamma ratios. -/
noncomputable def gammaIntegrand (a : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  Real.exp (-t) / t * (gammaProduct 0 p ps - gammaProduct (a*t) p ps)

/-- The unnormalized Meijer-Nørlund logarithmic integral for all positive real beta
pairs, and a certified truncation to any compact interval away from zero. -/
theorem main :
    ∀ (a σ : ℝ) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)), 0 < a → 0 < σ →
      (∀ q ∈ p :: ps, σ < q.1 ∧ 0 < q.2) →
      (∀ s : ℝ, -σ ≤ s →
        IntegrableOn (fun x => Real.exp (-s * x) * logDensity p ps x) (Ioi (0 : ℝ)) ∧
        (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * logDensity p ps x) = gammaProduct s p ps) ∧
      IntegrableOn (fun x => Real.log (1+a*x) * logDensity p ps x) (Ioi (0 : ℝ)) ∧
      IntegrableOn (gammaIntegrand a p ps) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), Real.log (1+a*x) * logDensity p ps x) =
        (∫ t in Ioi (0 : ℝ), gammaIntegrand a p ps t) ∧
      (∀ ε T : ℝ, 0 < ε → ε ≤ T →
        let error := (∫ x in Ioi (0 : ℝ), Real.log (1+a*x) * logDensity p ps x) -
          (∫ t in Ioc ε T, gammaIntegrand a p ps t)
        0 ≤ error ∧ error ≤ ε * (a / σ * gammaProduct (-σ) p ps) +
          Real.exp (-T) / T * gammaProduct 0 p ps) := by
  sorry

end OMA.S_mo_190560
