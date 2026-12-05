import Mathlib

/-!
# The black soliton stability-index integral

Dmitry E. Pelinovsky and Michael Plum, *Dynamics of the black soliton in a
regularized nonlinear Schrödinger equation*, the explicit integral evaluation
in the proof of Lemma 3.2.
https://arxiv.org/abs/2304.04823

After moving the derivatives onto the soliton derivative, the stability index
is the integral of the displayed product of hyperbolic secant polynomials.
Its value vanishes at the threshold identified in the lemma.
-/

namespace OMA.S_arxiv_2304_04823

open MeasureTheory

noncomputable def sechSq (x : ℝ) : ℝ := 1 / Real.cosh x ^ 2

noncomputable def indexIntegrand (ε x : ℝ) : ℝ :=
  ((1 - 4 * ε ^ 2) * sechSq x + 6 * ε ^ 2 * sechSq x ^ 2) *
    (-(1 + 2 * ε ^ 2) / 2 + (3 / 2) * ε ^ 2 * sechSq x)

theorem main : ∀ ε : ℝ, Integrable (indexIntegrand ε) ∧
    (∫ x : ℝ, indexIntegrand ε x) = -1 + (8 / 5) * ε ^ 4 := by
  sorry

end OMA.S_arxiv_2304_04823
