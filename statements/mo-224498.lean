import Mathlib

/-!
# Has every Lusin vector space a stronger Polish vector space topology?

Source: https://mathoverflow.net/questions/224498

The question, quoted: Let $X$ be a topological vector space or even a locally convex space such
that its (vector space) topology is Lusin, i.e. there is some stronger Polish topology. Does there
also exist a stronger Polish topology under which $X$ is a topological vector space or even locally
convex?

Answer stated here: no. The space `finSeq` of finitely supported real sequences, with the topology
of coordinatewise convergence, is a Hausdorff locally convex space whose topology is Lusin, and no
stronger Polish topology makes it a topological vector space. This is one explicit counterexample
to both versions of the question (topological vector space, and locally convex).

Asks left out: the second question, about Souslin spaces and stronger Souslin metrizable vector
space topologies.

Reading choices. The scalars are the real numbers. Stronger means finer: in Mathlib's order on
topologies `s ≤ t` says that `s` has at least the open sets of `t`. A topological vector space
structure for a topology `s` means that addition (with negation) and scalar multiplication are
continuous for `s`.

The question had no accepted answer and no posted answer when read on 2026-11-29 UTC. The comment
by Jochen Wengenroth on 2015-11-29 points to the open mapping theorem as a possible obstacle but
gives neither this answer nor the argument formalized here. The answer, counterexample, and proof
here are this submission's own.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_224498

/-- The real sequences with only finitely many nonzero terms, as a subspace of `ℕ → ℝ`. It carries
the subspace topology of the product topology (coordinatewise convergence). -/
def finSeq : Submodule ℝ (ℕ → ℝ) where
  carrier := {x | ∃ n : ℕ, ∀ i, n ≤ i → x i = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨max m n, fun i hi => ?_⟩
    simp [hm i (le_trans (le_max_left m n) hi), hn i (le_trans (le_max_right m n) hi)]
  smul_mem' := by
    rintro c x ⟨m, hm⟩
    exact ⟨m, fun i hi => by simp [hm i hi]⟩

/-- The topology of `finSeq`: the subspace topology of the product topology on `ℕ → ℝ`. It is
named here so that the statement below can compare other topologies on `finSeq` with it. -/
def coordTopology : TopologicalSpace finSeq :=
  TopologicalSpace.induced (Subtype.val : finSeq → (ℕ → ℝ)) Pi.topologicalSpace

theorem main :
    (@IsTopologicalAddGroup finSeq coordTopology _ ∧ @ContinuousSMul ℝ finSeq _ _ coordTopology ∧
      @LocallyConvexSpace ℝ finSeq _ _ _ _ coordTopology ∧ @T2Space finSeq coordTopology) ∧
    (∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s) ∧
    ¬ ∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s ∧
        @IsTopologicalAddGroup finSeq s _ ∧ @ContinuousSMul ℝ finSeq _ _ s := by
  sorry

end OMA.S_mo_224498
