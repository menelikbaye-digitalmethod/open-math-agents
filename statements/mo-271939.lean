import Mathlib

/-!
# Hall's condition gives a fractional perfect matching

Source: https://mathoverflow.net/questions/271939

Question (MathOverflow 271939). For a bipartite graph `G = (S, T, E)` with `|S| = |T|`, the
following are equivalent: (1) `G` has a perfect matching; (2) there are nonnegative edge weights
such that the weights at every vertex sum to `1`; (3) every `S₁ ⊆ S` has at least `|S₁|`
neighbours in `T`. The asker notes that (1) ⇒ (2) ⇒ (3) are obvious and asks for a simple proof
that (3) implies (2) which avoids proving (1).

`main` states the implication (3) ⇒ (2).

Translation choices: `S` and `T` are both `Fin n`; the edge set is a decidable relation
`adj : Fin n → Fin n → Prop` (`adj s t` means `s ∈ S` is joined to `t ∈ T`). Weights are real
numbers `w s t ≥ 0`, vanishing on non-edges, with all row sums and all column sums equal to `1`.
-/

namespace OMA.S_mo_271939

/-- Hall's condition implies a nonnegative edge weighting with all vertex sums `1`. -/
theorem main : ∀ (n : ℕ) (adj : Fin n → Fin n → Prop) [DecidableRel adj],
    (∀ S₁ : Finset (Fin n),
      S₁.card ≤ (S₁.biUnion (fun s => Finset.univ.filter (fun t => adj s t))).card) →
    ∃ w : Fin n → Fin n → ℝ, (∀ s t, 0 ≤ w s t) ∧ (∀ s t, ¬ adj s t → w s t = 0) ∧
      (∀ s, ∑ t, w s t = 1) ∧ (∀ t, ∑ s, w s t = 1) := by
  sorry

end OMA.S_mo_271939
