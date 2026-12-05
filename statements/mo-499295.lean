import Mathlib

/-!
# The topological Massey–Cohen immersion bound

Source: https://mathoverflow.net/questions/499295

This states the sharp-bound question for closed topological manifolds of dimension
at least two. The upper bound is `2n - α(n)`, where `α(n)` counts the ones in the
binary expansion. For sharpness the question proposes the product of the real
projective spaces whose dimensions are the powers of two appearing in that
expansion. An immersion means a map that is a topological embedding on a
neighborhood of each point.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_499295

universe u

/-- Real projective d-space as the quotient of the unit sphere by antipodal identification. -/
abbrev RealProjective (d : ℕ) :=
  Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
    x.val = -y.val)

/-- The product indexed by the nonzero binary digits of n. -/
abbrev ProjectiveProduct (n : ℕ) :=
  (i : {j : ℕ // n.testBit j = true}) → RealProjective (2 ^ i.val)

/-- A topological immersion into real Euclidean space of dimension d. -/
def AdmitsTopologicalImmersion (M : Type u) [TopologicalSpace M] (d : ℕ) : Prop :=
  ∃ f : M → EuclideanSpace ℝ (Fin d), Continuous f ∧
    ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      Topology.IsEmbedding (fun y : U => f y)

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      let d := 2 * n - (Nat.digits 2 n).count 1
      (∀ (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
        AdmitsTopologicalImmersion M d) ∧
      ¬ AdmitsTopologicalImmersion (ProjectiveProduct n) (d - 1) := by
  sorry

end OMA.S_mo_499295
