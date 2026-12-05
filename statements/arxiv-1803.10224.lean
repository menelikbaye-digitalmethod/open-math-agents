import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Asymptotics
open scoped Topology

namespace OMA.S_arxiv_1803_10224

/-- The cusp branch in Proposition 4.1 of Raman, arXiv:1803.10224.
Here q is the normalized local parameter of (15), and A is the regular part
of the normalized Hauptmodul. The two roots realize (45), with the
quadratic remainder of (46). -/
theorem main :
    ∀ (j A : ℂ → ℂ) (d : ℂ), d ≠ 0 → ContinuousAt A 0 →
      (∀ᶠ q in 𝓝[≠] (0 : ℂ), j q = d * (q⁻¹ + A q)) →
      ∃ x r s : ℂ → ℂ,
        ((fun q => x q - q / 4) =O[𝓝[≠] (0 : ℂ)] (fun q => q ^ (2 : ℕ))) ∧
        (∀ᶠ q in 𝓝[≠] (0 : ℂ),
          r q ^ (2 : ℕ) = j q - d ∧ s q ^ (2 : ℕ) = j q ∧
          x q - 1 ≠ 0 ∧ r q + s q ≠ 0 ∧
          x q / (x q - 1) = (r q - s q) / (r q + s q)) ∧
        ∀ (y r' s' : ℂ → ℂ), Tendsto y (𝓝[≠] (0 : ℂ)) (𝓝 0) →
          (∀ᶠ q in 𝓝[≠] (0 : ℂ),
            r' q ^ (2 : ℕ) = j q - d ∧ s' q ^ (2 : ℕ) = j q ∧
            y q - 1 ≠ 0 ∧ r' q + s' q ≠ 0 ∧
            y q / (y q - 1) = (r' q - s' q) / (r' q + s' q)) →
          y =ᶠ[𝓝[≠] (0 : ℂ)] x := by sorry

end OMA.S_arxiv_1803_10224
