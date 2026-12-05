import Mathlib

/-!
The variance of a scaled sum of n pairwise independent square-integrable
variables with common variance v is c²nv. In the question, taking centered
indicator variables and c=n^{(α−1)/2} exposes the extra n^α variance factor;
no convergence-in-distribution conclusion is asserted here.

Source: https://mathoverflow.net/questions/237257
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_237257

open MeasureTheory ProbabilityTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) (c v : ℝ),
    (∀ i, MemLp (X i) 2 μ) →
    (∀ i j, i ≠ j → IndepFun (X i) (X j) μ) →
    (∀ i, variance (X i) μ = v) →
    variance (fun ω => c * ∑ i, X i ω) μ = c^2 * (n : ℝ) * v := by sorry

end OMA.S_mo_237257