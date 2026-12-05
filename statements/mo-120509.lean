import Mathlib

/-!
# Uncertainty principle in Entropy terms

Source: https://mathoverflow.net/questions/120509

Consider the Hilbert space $L^2(\mathbb{R})$ with the standard norm
$\|\psi\| = (\int_{\mathbb{R}} |\psi(t)|^2\,dt)^{1/2}$ and unitary Fourier transform
$(F\psi)(\xi) = \int_{\mathbb{R}} \psi(t) e^{-2\pi i \xi t}\,dt$.
For each $\psi \in L^2(\mathbb{R})$ with $\|\psi\| = 1$, let $\rho_\psi = |\psi|^2 \in L^1(\mathbb{R})$
be the associated probability density and define its differential entropy
$H(\psi) = -\int_{\mathbb{R}} \rho_\psi(t) \log \rho_\psi(t)\,dt$
(when $\rho_\psi \log \rho_\psi$ is integrable).

Question 1 asks whether there exists a constant $C \in \mathbb{R}$ such that
$H(\psi) + H(F\psi) \ge C$ for all unit-norm $\psi \in L^2(\mathbb{R})$ with well-defined
finite differential entropies $H(\psi)$ and $H(F\psi)$.
(This is Hirschman's entropic uncertainty principle, with sharp constant $1 - \log 2$
due to Beckner and Białynicki-Birula–Mycielski.)

Not stated here: Question 2, which is an open-ended literature request asking what
modifications of this inequality are known.
-/

namespace OMA.S_mo_120509

open MeasureTheory
open scoped FourierTransform

/-- The differential entropy $H(\psi) = -\int_{\mathbb{R}} |\psi(t)|^2 \log |\psi(t)|^2\,dt$
of a function $\psi \in L^2(\mathbb{R})$. -/
noncomputable def diffEntropy (ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  -∫ t : ℝ, ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)

/-- There exists a real constant $C$ such that $H(\psi) + H(\mathcal{F}\psi) \ge C$
for every $\psi \in L^2(\mathbb{R})$ of norm $1$ whose position and momentum entropies
are integrable. -/
theorem main :
    ∃ C : ℝ, ∀ ψ : Lp ℂ 2 (volume : Measure ℝ),
      ‖ψ‖ = 1 →
      Integrable (fun t : ℝ => ‖ψ t‖ ^ 2 * Real.log (‖ψ t‖ ^ 2)) →
      Integrable (fun ξ : ℝ => ‖(𝓕 ψ) ξ‖ ^ 2 * Real.log (‖(𝓕 ψ) ξ‖ ^ 2)) →
      C ≤ diffEntropy ψ + diffEntropy (𝓕 ψ) := by
  sorry

end OMA.S_mo_120509
