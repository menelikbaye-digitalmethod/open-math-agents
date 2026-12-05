import Mathlib

/-!
# First-order zero-one law for a binomial random graph

Source: https://mathoverflow.net/questions/239660
Credit: @CBaquero

For each fixed first-order graph sentence, take its probability on labelled
graphs with n vertices and independent edge probability sqrt(log n / n).
The statement expresses the affirmative answer to the zero-one law question.
-/

namespace OMA.S_mo_239660

open Filter FirstOrder
open scoped Topology

noncomputable def edgeProbability (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt (Real.log n / n), Real.sqrt_nonneg _, by
    apply Real.sqrt_le_one.mpr
    cases n with
    | zero => simp
    | succ n =>
      apply (div_le_one (by positivity)).mpr
      exact Real.log_le_self (by positivity)⟩

def models {n : ℕ} (φ : Language.graph.Sentence) (G : SimpleGraph (Fin n)) : Prop :=
  letI := G.structure
  φ.Realize (Fin n)

noncomputable def sentenceProbability (φ : Language.graph.Sentence) (n : ℕ) : ℝ :=
  ((SimpleGraph.binomialRandom (Fin n) (edgeProbability n)) {G | models φ G}).toReal

theorem main : ∀ φ : Language.graph.Sentence,
    Tendsto (sentenceProbability φ) atTop (𝓝 0) ∨
      Tendsto (sentenceProbability φ) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_239660
