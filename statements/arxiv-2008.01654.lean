import Mathlib

/-!
# Riemann–Liouville half integrals of square-root spikes

Viviane Baladi and Daniel Smania, *Fractional susceptibility functions for the
quadratic family: Misiurewicz-Thurston parameters*, Lemma 3.1.
https://arxiv.org/abs/2008.01654

The right half integral of the right spike and the left half integral of the
left spike are Heaviside jumps of height `sqrt π`. In the integral below, `u`
is distance from the parameter endpoint in the direction of integration and
`d` is the signed distance to the spike. The spike support restricts `u` to
the open interval from zero to `d`.
-/

namespace OMA.S_arxiv_2008_01654

noncomputable def halfSpikeIntegral (d : ℝ) : ℝ :=
  (∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) /
    Real.Gamma (1 / 2)

theorem main : ∀ c x t : ℝ,
    halfSpikeIntegral (x - (c + t)) = (if c + t < x then Real.sqrt Real.pi else 0) ∧
    halfSpikeIntegral (c + t - x) = (if x < c + t then Real.sqrt Real.pi else 0) := by
  sorry

end OMA.S_arxiv_2008_01654
