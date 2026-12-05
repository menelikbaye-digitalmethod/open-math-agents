import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp

namespace OMA.S_arxiv_2011_11206

open Filter Set
open scoped Topology

/-- The real positive radial action with weights p on the two complex coordinates. -/
noncomputable def dilate (p : ℕ × ℕ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (t ^ p.1 • z.1, t ^ p.2 • z.2)

def Critical (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : Prop :=
  ¬ Function.Surjective (fderiv ℝ f z)

/-- A positive weight is in A(f) if no analytic critical arc has two nonzero
leading coefficients in those weights. The scaled limits encode the leading terms. -/
def GoodWeight (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) : Prop :=
  ∀ (γ : ℝ → ℂ × ℂ) (a b : ℂ), AnalyticAt ℝ γ 0 → γ 0 = 0 →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), Critical f (γ t)) →
    Tendsto (fun t => (t ^ p.1)⁻¹ • (γ t).1) (𝓝[>] (0 : ℝ)) (𝓝 a) →
    Tendsto (fun t => (t ^ p.2)⁻¹ • (γ t).2) (𝓝[>] (0 : ℝ)) (𝓝 b) →
    a = 0 ∨ b = 0

/-- Araújo dos Santos and Sanchez Quiceno, arXiv:2011.11206v4,
Proposition 3.3, first assertion. Differentiability and the radial scaling
law are the properties of radial mixed polynomials used by the proof. -/
theorem main : ∀ (f : ℂ × ℂ → ℂ) (p : ℕ × ℕ) (d : ℕ),
    Differentiable ℝ f → 0 < p.1 → 0 < p.2 →
    (∀ t : ℝ, 0 < t → ∀ z, f (dilate p t z) = t ^ d • f z) →
    (GoodWeight f p ↔ ∀ q : ℕ × ℕ, 0 < q.1 → 0 < q.2 → GoodWeight f q) := by
  sorry

end OMA.S_arxiv_2011_11206
