import Mathlib

/-!
# Finite p-groups as rational points of connected unipotent groups

Source: https://mathoverflow.net/questions/69397

The question asks whether every finite p-group is the group of rational
points of a connected unipotent algebraic group over the prime field. Over
this perfect field such a group can be represented as a geometrically
connected closed subgroup of an upper unitriangular matrix group. Equations
over the prime field define its geometric points, and the preimage under
extension of scalars gives its rational points.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_69397

/-- The common zeros of a family of polynomials in the matrix entries. -/
def matrixZeros {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n × Fin n) k)) : Set (Matrix (Fin n) (Fin n) K) :=
  {M | ∀ f ∈ S, MvPolynomial.eval₂ (algebraMap k K) (fun ij => M ij.1 ij.2) f = 0}

/-- The Zariski topology on affine matrix space. -/
abbrev zariskiMatrix (K : Type*) [Field K] (n : ℕ) :
    TopologicalSpace (Matrix (Fin n) (Fin n) K) :=
  TopologicalSpace.generateFrom
    {U | ∃ S : Set (MvPolynomial (Fin n × Fin n) K), U = (matrixZeros S)ᶜ}

/-- A geometric-point presentation of a connected unipotent group over `k`. -/
def IsConnectedUnipotent {k : Type*} [Field k] {n : ℕ}
    (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure k))) : Prop :=
  let matrices := (fun g : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure k) =>
    (g : Matrix (Fin n) (Fin n) (AlgebraicClosure k))) '' (U : Set _)
  (∀ M ∈ matrices, (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧
    (∃ S : Set (MvPolynomial (Fin n × Fin n) k), matrices = matrixZeros S) ∧
    @IsConnected _ (zariskiMatrix (AlgebraicClosure k) n) matrices

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type*) [Group G] [Finite G],
      IsPGroup p G →
      ∃ (n : ℕ) (U : Subgroup (Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure (ZMod p)))),
        IsConnectedUnipotent U ∧
          Nonempty (G ≃* U.comap (Matrix.GeneralLinearGroup.map
            (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))) := by
  sorry

end OMA.S_mo_69397
