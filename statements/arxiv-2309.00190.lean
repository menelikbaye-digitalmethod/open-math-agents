import Mathlib

namespace OMA.S_arxiv_2309_00190

open Filter
open scoped Topology

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

/-- Total variation distance between the union of a uniform ordered pair
of edge-disjoint regular graphs and the uniform graph of the combined
degree. Every union in the first law is itself of the combined degree. -/
private noncomputable def unionDistance (n d₁ d₂ : ℕ) : ℝ := by
  classical
  let pairs := ((regularGraphs n d₁).product (regularGraphs n d₂)).filter
    fun pair => Disjoint pair.1 pair.2
  let targets := regularGraphs n (d₁ + d₂)
  exact (1 / 2 : ℝ) * targets.sum fun G =>
    let count := (pairs.filter fun pair => pair.1 ⊔ pair.2 = G).card
    |(count : ℝ) / pairs.card - 1 / (targets.card : ℝ)|

/-- Isaev, McKay, Southwell and Zhukovskii, arXiv:2309.00190,
Conjecture 1.2 (https://arxiv.org/html/2309.00190).
When the combined degree grows, the edge-disjoint union law and the
uniform law at that degree have total variation distance tending to zero.
On a finite space this is equivalent to a coupling whose disagreement
probability tends to zero. The evenness conditions are the usual
admissibility conditions for the two regular graph degrees. -/
theorem main :
    ∀ d₁ d₂ : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop,
        d₁ n + d₂ n ≤ n - 1 ∧ Even (n * d₁ n) ∧ Even (n * d₂ n)) →
      Tendsto (fun n => d₁ n + d₂ n) atTop atTop →
      Tendsto (fun n => unionDistance n (d₁ n) (d₂ n)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2309_00190
