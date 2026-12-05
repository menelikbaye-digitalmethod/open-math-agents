import Mathlib

/-!
# The first-order zero-one law for stochastic block models

Source: SagarM, https://mathoverflow.net/questions/460186
Credit: @Ho2ru

The number of blocks, their probabilities, and the matrix of connection
probabilities are fixed while the number of vertices tends to infinity.
The sentence is in the language of simple graphs.
-/

namespace OMA.S_mo_460186

open scoped BigOperators

/-- Probability of the sampled block labels and the sampled graph, jointly.
Each unordered pair of distinct vertices contributes its edge probability
or its complementary probability, according to the graph. -/
noncomputable def sampleWeight {k n : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ) (label : Fin n → Fin k)
    (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact (∏ v : Fin n, p (label v)) *
    ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
      if G.Adj e.1 e.2 then W (label e.1) (label e.2)
      else 1 - W (label e.1) (label e.2)

/-- The sentence is evaluated on the graph after forgetting its block labels. -/
def satisfies {n : ℕ} (G : SimpleGraph (Fin n))
    (sentence : FirstOrder.Language.graph.Sentence) : Prop :=
  letI : FirstOrder.Language.graph.Structure (Fin n) := G.structure
  FirstOrder.Language.Sentence.Realize (Fin n) sentence

noncomputable def sentenceProbability {k : ℕ} (p : Fin k → ℝ)
    (W : Fin k → Fin k → ℝ)
    (sentence : FirstOrder.Language.graph.Sentence) (n : ℕ) : ℝ := by
  classical
  exact ∑ label : Fin n → Fin k, ∑ G : SimpleGraph (Fin n),
    if satisfies G sentence then sampleWeight p W label G else 0

/-- Every first-order graph sentence has limiting probability zero or one. -/
theorem main :
    ∀ (k : ℕ), 0 < k → ∀ (p : Fin k → ℝ) (W : Fin k → Fin k → ℝ),
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      (∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) → (∀ i j, W i j = W j i) →
      ∀ sentence : FirstOrder.Language.graph.Sentence,
        Filter.Tendsto (fun n : ℕ => sentenceProbability p W sentence (n + 1))
          Filter.atTop (nhds (0 : ℝ)) ∨
        Filter.Tendsto (fun n : ℕ => sentenceProbability p W sentence (n + 1))
          Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_460186
