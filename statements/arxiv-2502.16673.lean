import Mathlib

/-!
# An intermediate value lemma for a two-variable function

Source: https://arxiv.org/abs/2502.16673 (Ezequiel Smucler, James M. Robins, Andrea Rotnitzky,
*On the asymptotic validity of confidence sets for linear functionals of solutions to integral
equations*, Appendix, Lemma 4 (label lemma:intermediate_value))

> Let ψ(γ,η) be a continuous function defined over ℝ × (ℝ ∖ {0}) that satisfies:
> 1. For all ζ ∈ ℝ there exists γ(ζ) such that ψ(γ(ζ),η) → ζ when η → 0.
> 2. γ(ζ) is increasing in ζ.
> Then for all ζ ∈ ℝ there exists a sequence {(γ_t,η_t)}_{t≥1} such that (γ_t)_{t≥1} is
> bounded, η_t → 0 when t → ∞ and ψ(γ_t,η_t) = ζ for all t.

What is stated: the lemma exactly. The function ψ is given as a map ℝ → ℝ → ℝ that is only
assumed continuous (jointly) on ℝ × (ℝ ∖ {0}); its values at η = 0 play no role. The map
ζ ↦ γ(ζ) of hypothesis 1 is part of the data, and "increasing" in hypothesis 2 is read as
`Monotone` (non-decreasing), the weaker hypothesis. The sequence (η_t) lies in the domain,
i.e. η_t ≠ 0 for all t.

Conventions: joint continuity on ℝ × (ℝ ∖ {0}) is `ContinuousOn (Function.uncurry ψ)
(Set.univ ×ˢ {0}ᶜ)`; "η → 0" with η ∈ ℝ ∖ {0} is the punctured neighbourhood filter `𝓝[≠] 0`;
sequences indexed by t ≥ 1 are written as maps ℕ → ℝ (the index shift is immaterial);
"bounded" means ∃ C, ∀ t, |γ_t| ≤ C.
-/

namespace OMA.S_arxiv_2502_16673

open Filter Topology

theorem main :
    ∀ (ψ : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ {0}ᶜ) →
      (∀ ζ : ℝ, Tendsto (fun η => ψ (γ ζ) η) (𝓝[≠] 0) (𝓝 ζ)) →
      Monotone γ →
      ∀ ζ : ℝ, ∃ γs ηs : ℕ → ℝ,
        (∃ C : ℝ, ∀ t, |γs t| ≤ C) ∧ (∀ t, ηs t ≠ 0) ∧ Tendsto ηs atTop (𝓝 0) ∧
          ∀ t, ψ (γs t) (ηs t) = ζ := by
  sorry

end OMA.S_arxiv_2502_16673
