import Mathlib

/-!
# Derive KL divergence from Bregman divergence

Source: https://mathoverflow.net/questions/413026
Credit: @joaonevess

Question: Is there some derivation of KL divergence from functional Bregman
divergence or some generalized Bregman divergence for general continuous
distributions?

The posted answer takes the integral of the negative Shannon entropy density
$t\log t$ as the generating functional. The generalized Bregman divergence is
the integral of the pointwise difference between $p\log p$ and its tangent
approximation at $q$. At $q>0$ the derivative is $1+\log q$ as in the answer.
At $q=0$ we use the extended-real boundary values, zero if $p=0$ and infinity
if $p>0$. The integral is a nonnegative extended Lebesgue integral.

The measurable nonnegative densities are normalized to mass one. In the
continuous case the common base measure is Lebesgue measure. Allowing an
arbitrary base measure gives the same formula without an integrability
assumption on the separate entropy terms. The two laws are constructed from
the densities using withDensity. The other side uses Mathlib's independent
definition of relative entropy via the Radon–Nikodym derivative and absolute
continuity. No numerical data are needed.
-/

namespace OMA.S_mo_413026

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

noncomputable def entropyDensity (t : ℝ) : ℝ := t * Real.log t

noncomputable def entropyBregman (p q : ℝ≥0) : ℝ≥0∞ :=
  if q = 0 then (if p = 0 then 0 else ∞)
  else ENNReal.ofReal (entropyDensity p - entropyDensity q -
    deriv entropyDensity q * ((p : ℝ) - q))

theorem main : ∀ {α : Type*} [MeasurableSpace α] (base : Measure α)
    (p q : α → ℝ≥0), Measurable p → Measurable q →
    (∫⁻ x, (p x : ℝ≥0∞) ∂base) = 1 → (∫⁻ x, (q x : ℝ≥0∞) ∂base) = 1 →
    klDiv (base.withDensity (fun x ↦ (p x : ℝ≥0∞)))
        (base.withDensity (fun x ↦ (q x : ℝ≥0∞))) =
      ∫⁻ x, entropyBregman (p x) (q x) ∂base := by
  sorry

end OMA.S_mo_413026
