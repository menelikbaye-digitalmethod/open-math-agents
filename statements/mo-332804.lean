import Mathlib

/-!
# Asymptotic bound on minimum epsilon cover of arbitrary manifolds

Let `M ⊂ ℝ^d` be a nonempty compact smooth `k`-dimensional manifold embedded in `ℝ^d`.
Let `𝒩(ε)` denote the minimal cardinality of an `ε`-cover `P` of `M`, i.e., a finite set
`P ⊂ ℝ^d` such that for every `x ∈ M` there exists `p ∈ P` with `‖x - p‖₂ < ε`.
Then `𝒩(ε) ∈ Θ(1 / ε^k)` as `ε → 0⁺`.

Source: https://mathoverflow.net/questions/332804
-/

namespace OMA.S_mo_332804

open scoped Manifold ContDiff Topology

/-- The minimal cardinality of a finite `ε`-cover of `S ⊆ ℝ^d` in the Euclidean norm. -/
noncomputable def coveringNumber {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧
    ∀ x ∈ S, ∃ p ∈ P, ‖x - p‖ < ε}

theorem main :
    ∀ (d k : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
      [IsManifold (𝓡 k) ∞ M] [CompactSpace M] [Nonempty M]
      (ι : M → EuclideanSpace ℝ (Fin d)),
      Manifold.IsSmoothEmbedding (𝓡 k) (𝓡 d) ∞ ι →
      (fun ε : ℝ => (coveringNumber (Set.range ι) ε : ℝ)) =Θ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => 1 / ε ^ k) := by
  sorry

end OMA.S_mo_332804
