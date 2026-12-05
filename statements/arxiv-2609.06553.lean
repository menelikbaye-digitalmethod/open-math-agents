import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2609_06553

abbrev FaceMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- Entrywise application of the cubic for trisected dihedral angles. -/
noncomputable def normalGram (K : FaceMatrix) : FaceMatrix :=
  Matrix.of (fun i j => (3 * K i j - (K i j) ^ 3) / 2)

/-- The regular Morley condition from equation (5), with positive scales. -/
def RegularMorley (K H : FaceMatrix) : Prop :=
  ∃ d : Fin 4 → ℝ, (∀ i, 0 < d i) ∧
    H = K * ((4 : ℝ) • Matrix.diagonal (fun i => (d i) ^ 2) -
      Matrix.vecMulVec d d) * K

/-- Tran, Conjecture 8.5, the Gram matrix form of the four-cross-edge conjecture. -/
theorem main :
    ∀ K : FaceMatrix, K.transpose = K →
      (∀ i, K i i = 1) →
      (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) →
      let H := normalGram K
      H.PosSemidef → H.rank = 3 →
      (∃ S : Fin 4 → ℝ, (∀ i, 0 < S i) ∧ H.mulVec S = 0) →
      RegularMorley K H →
      ∃ σ : Equiv.Perm (Fin 4),
        K (σ 0) (σ 2) = K (σ 0) (σ 3) ∧
        K (σ 0) (σ 2) = K (σ 1) (σ 2) ∧
        K (σ 0) (σ 2) = K (σ 1) (σ 3) := by
  sorry

end OMA.S_arxiv_2609_06553
