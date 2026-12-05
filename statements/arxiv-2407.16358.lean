import Mathlib.Analysis.Complex.Circle

namespace OMA.S_arxiv_2407_16358

/-- Local stabilizer criterion in Lemma 3.1. Identify the tangent plane with ℂ and
write an invariant real line as the span of its nonzero generator. -/
theorem main : ∀ (G : Subgroup Circle),
    (∃ v : ℂ, v ≠ 0 ∧ ∀ g ∈ G, ∃ r : ℝ, (g : ℂ) * v = (r : ℂ) * v) ↔
      ∀ g ∈ G, g = 1 ∨ g = -1 := by
  sorry

end OMA.S_arxiv_2407_16358
