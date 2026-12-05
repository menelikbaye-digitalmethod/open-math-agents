import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2111_10976

universe u

def QuasiAlgebraicallyClosed (F : Type u) [Field F] : Prop :=
  ∀ (m e : ℕ), 0 < e → e < m → ∀ P : MvPolynomial (Fin m) F,
    P.IsHomogeneous e → ∃ x : Fin m → F, x ≠ 0 ∧ MvPolynomial.eval x P = 0

abbrev PlaneMatrix (F : Type u) (n r : ℕ) :=
  Matrix (Fin (n + 1)) (Fin (r + 1)) F

def IsPlaneIn {F : Type u} [Field F] {n r : ℕ}
    (P : MvPolynomial (Fin (n + 1)) F) (A : PlaneMatrix F n r) : Prop :=
  Function.Injective A.mulVecLin ∧
    MvPolynomial.bind₁
      (fun i => ∑ j : Fin (r + 1), MvPolynomial.C (A i j) * MvPolynomial.X j) P = 0

/-- Theorem 1.2 on the existence and extension of rational planes in a hypersurface. -/
theorem main :
    ∀ (F : Type u) [Field F], QuasiAlgebraicallyClosed F →
      ∀ (n d r : ℕ), 0 < d → 0 < r → r + (d + r).choose (r + 1) ≤ n →
        ∀ P : MvPolynomial (Fin (n + 1)) F, P ≠ 0 → P.IsHomogeneous d →
          (∃ A : PlaneMatrix F n r, IsPlaneIn P A) ∧
          (∀ (s : ℕ), s < r → ∀ B : PlaneMatrix F n s, IsPlaneIn P B →
            ∃ A : PlaneMatrix F n r, IsPlaneIn P A ∧
              LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) := by
  sorry

end OMA.S_arxiv_2111_10976
