import Mathlib

/-!
# Angular cancellation for the axisymmetric Euler kernel

Kyudong Choi, In-Jee Jeong, and Deokwoo Lim, *Global regularity for some
axisymmetric Euler flows in ℝᵈ*, the zeroth and first angular coefficients
in the large-s expansion in the proof of Lemma 2.2.
https://arxiv.org/abs/2212.11461

The cosine moment vanishes by reflection about π/2. The moment with the
additional factor 1 − cos θ is strictly negative, giving the nonzero
coefficient of the first surviving power in the expansion.
-/

namespace OMA.S_arxiv_2212_11461

theorem main : ∀ (d : ℕ), 3 ≤ d →
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ (d - 3)) = 0 ∧
      (∫ θ in (0 : ℝ)..Real.pi,
        Real.cos θ * Real.sin θ ^ (d - 3) * (1 - Real.cos θ)) < 0 := by
  sorry

end OMA.S_arxiv_2212_11461
