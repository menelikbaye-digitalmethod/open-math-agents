import Mathlib

/-!
# Quadratic growth of the lattice count below a three-slope polygon

Joe Kramer-Miller, *Some unlikely intersections between the Torelli locus and Newton strata
in 𝒜_g*, lattice-point estimate in the proof of Lemma 2.14.
https://arxiv.org/abs/2006.04927

For a basic graph with successive slopes zero, one half, and one, let a be its first
breakpoint. On the left half of its dilation by g, the nonnegative lattice points
strictly below the graph lie in the triangle bounded by the horizontal axis, x = g,
and the line of slope one half starting at x = ag. Their count grows quadratically in g.
-/

namespace OMA.S_arxiv_2006_04927

noncomputable def latticeCount (a : ℝ) (g : ℕ) : ℕ := by
  classical
  exact ((Finset.range (g + 1) ×ˢ Finset.range (g + 1)).filter
    (fun p : ℕ × ℕ => 2 * (p.2 : ℝ) < (p.1 : ℝ) - a * g)).card

theorem main : ∀ a : ℝ, 0 ≤ a → a < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : ℕ, 0 < g →
      c * (g : ℝ) ^ 2 ≤ latticeCount a g ∧ latticeCount a g ≤ C * (g : ℝ) ^ 2 := by
  sorry

end OMA.S_arxiv_2006_04927
