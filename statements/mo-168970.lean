import Mathlib

/-!
# Do isonormal Gaussian processes have measurable sample paths?

Source: https://mathoverflow.net/questions/168970

The question: let H be a real separable Hilbert space and W = {W(h) : h ∈ H} a real-valued
stochastic process on a complete probability space (Ω, F, P). Assume that W is a centered Gaussian
family of random variables with E[W(h)W(g)] = ⟨h, g⟩ for all h, g ∈ H, that is, an isonormal
Gaussian process on H. The sample path of W at ω is the function h ↦ W(h, ω) from H to ℝ. Is it
true that for P-a.e. ω ∈ Ω, the sample path is (B(H), B(ℝ))-measurable, where B(H) and B(ℝ) are
the Borel σ-algebras?

The answer given here is no. `main` is the claim exactly as asked, and the proof file refutes it.

Reading. The probability space is complete (`P.IsComplete`) and each `W h` is a random variable
(measurable). A family of random variables is a centered Gaussian family when every finite real
linear combination of its members is a centered Gaussian variable (possibly degenerate), and for
such a family the covariance condition E[W(h)W(g)] = ⟨h, g⟩ says exactly that the variance of
`∑ i, a i * W (h i)` is `‖∑ i, a i • h i‖ ^ 2`. Both conditions together are the single hypothesis
that the law of every such combination is `gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2)`.

Asks left out: whether W has a modification with measurable paths, whether W is jointly measurable,
and the request for a reference.

The question had no accepted answer when read (2026-11-29 UTC). The answer and the proof here are
this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_168970

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : H → Ω → ℝ),
      P.IsComplete →
      (∀ h, Measurable (W h)) →
      (∀ (n : ℕ) (h : Fin n → H) (a : Fin n → ℝ),
        Measure.map (fun ω => ∑ i, a i * W (h i) ω) P
          = gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2)) →
      ∀ᵐ ω ∂P, Measurable (fun h => W h ω) := by
  sorry

end OMA.S_mo_168970
