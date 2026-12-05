import Mathlib

/-!
# The topology-mixing lemma for higher-rank valuations

Omid Amini and Hernan Iriarte, *Geometry of higher rank valuations*, Lemma 7.9.
https://arxiv.org/abs/2208.06237

The tropical topology is induced by the evaluations at all nonzero field
elements, where the target vectors carry the Euclidean topology. For a fixed
nonzero field element, its nonpositive locus in the lexicographic valuation
order is closed. The statement works on any subspace of valuations, including
the subspace of valuations of the function field with a center on the variety.
-/

namespace OMA.S_arxiv_2208_06237

abbrev Value (k : ℕ) := WithTop (Lex (Fin k → ℝ))

noncomputable def eval {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (f : Kˣ) : Fin k → ℝ :=
  ofLex ((v (f : K)).untopD 0)

noncomputable def tropicalTopology {K : Type*} [Field K] {k : ℕ}
    (S : Set (AddValuation K (Value k))) : TopologicalSpace S :=
  TopologicalSpace.induced (fun v : S => fun f : Kˣ => eval v.val f) inferInstance

theorem main : ∀ {K : Type*} [Field K] {k : ℕ}
    (S : Set (AddValuation K (Value k))) (f : Kˣ),
    @IsClosed S (tropicalTopology S) {v | v.val (f : K) ≤ 0} := by
  sorry

end OMA.S_arxiv_2208_06237
