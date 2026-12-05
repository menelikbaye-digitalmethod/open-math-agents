import Mathlib

/-!
# Eigenvalues of a sum of squares in a skew-symmetric Lie algebra representation

Source: https://mathoverflow.net/questions/158415

The question asks what the eigenvalues of the sum of the squares of the
operators associated to the vectors of an arbitrary Lie algebra basis say
about the representation. The formula in `main` identifies the eigenvalue
of any nonzero eigenvector as the negative sum of squared lengths of its
images, divided by its own squared length. In particular, the spectrum
is nonpositive and the zero eigenspace consists of the invariant vectors.
A disproof would contradict one of these conclusions or symmetry itself.

Formalization notes:
* The skew-symmetry condition in the source is over a real inner product space.
* The quadratic Lie algebra carries a symmetric, nondegenerate, invariant
  bilinear form. The basis of the Lie algebra is arbitrary.
* The Lie algebra action is a Lie homomorphism into the endomorphism algebra,
  with the commutator bracket. The sum uses composition of endomorphisms.
* Vectors invariant under the Lie algebra action are those annihilated by
  every operator of the representation.
-/

namespace OMA.S_mo_158415

open scoped BigOperators RealInnerProductSpace

theorem main :
    ∀ {L W ι : Type} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Fintype ι],
    letI : LieRing (Module.End ℝ W) := LieRing.ofAssociativeRing
    ∀ (B : LinearMap.BilinForm ℝ L) (_hB : B.IsSymm ∧ B.Nondegenerate)
    (_hInv : ∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (b : Module.Basis ι ℝ L) (ρ : L →ₗ⁅ℝ⁆ Module.End ℝ W)
    (hρ : ∀ (x : L) (u v : W), ⟪ρ x u, v⟫ = -⟪ρ x v, u⟫),
    let H : Module.End ℝ W := ∑ i, (ρ (b i)).comp (ρ (b i))
    H.IsSymmetric ∧
      (∀ (μ : ℝ) (w : W), w ≠ 0 → H w = μ • w →
        μ = -(∑ i, ‖ρ (b i) w‖ ^ 2) / ‖w‖ ^ 2 ∧ μ ≤ 0) ∧
      (∀ w : W, H w = 0 ↔ ∀ x : L, ρ x w = 0) := by
  sorry

end OMA.S_mo_158415
