import Mathlib

/-!
# Analyticity of the complementary-error-function cutoff

Source: https://mathoverflow.net/questions/375632/
At positive magnitude n+1 the round sphere Dirac operator shifted by +1
has signed multiplicity 2n-2(n+2)=-4, using the round two-sphere spectrum
in Christian Bär, J. Math. Soc. Japan 48 (1996), 69–83.
The second example has one unpaired positive eigenvalue +1.
-/

namespace OMA.S_mo_375632

open Filter Set MeasureTheory
open scoped Topology

/-- Standard complementary error function. -/
noncomputable def erfc (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t : ℝ in Ioi x, Real.exp (-(t^2))

/-- At magnitude m=n+1, the shifted round two-sphere Dirac operator has
2n positive and 2(n+2) negative eigenvalues counted with multiplicity.
The zero modes are omitted. -/
def imbalance (n : ℕ) : ℤ := (2*n : ℕ) - (2*(n+2) : ℕ)

noncomputable def cutoff (β : ℝ) : ℝ :=
  ∑' n : ℕ, (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β)

noncomputable def continuedEta (s : ℂ) : ℂ := -4 * riemannZeta s

theorem main :
    ((∀ s : ℂ, 2 < s.re →
      continuedEta s = ∑' n : ℕ, (imbalance n : ℂ) / (n+1 : ℂ)^s) ∧
    AnalyticAt ℂ continuedEta 0 ∧ continuedEta 0 = 2 ∧
    (∀ β : ℝ, 0 < β → Summable (fun n : ℕ =>
      (imbalance n : ℝ) * erfc ((n+1 : ℝ) * Real.sqrt β))) ∧
    Tendsto cutoff (𝓝[>] (0 : ℝ)) atBot ∧
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] cutoff) ∧
    (Tendsto (fun β => erfc (Real.sqrt β)) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    ¬ ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f =ᶠ[𝓝[>] 0] fun β => erfc (Real.sqrt β)) := by
  sorry

end OMA.S_mo_375632
