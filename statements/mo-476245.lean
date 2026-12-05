import Mathlib

/-!
# Are ideals which are close to homogeneous subspaces close to homogeneous ideals?

Source: https://mathoverflow.net/questions/476245
Credit: @jwr404

For `n, m ≥ 1`, let `P_{n,m} = ℝ[X₁, ..., Xₙ] / (X^α : |α| = m)` be the finite-dimensional
ring of polynomials of degree `< m` with truncated multiplication and the `ℓ₂` norm on
monomial coefficients, of dimension `D = dim P_{n,m}`. Using the Grassmannian Hausdorff metric
`d(V, W) = d_H(V ∩ B, W ∩ B)` (where `B` is the closed unit ball), the post asks for a
quantitative bound: do there exist universal constants `A > 0` and `k : ℕ` such that for all
`n, m ≥ 1`, `ε ∈ (0, 1/2)`, any ideal `I ⊆ P_{n,m}` and homogeneous subspace `V ⊆ P_{n,m}`
with `d(I, V) < A * ε ^ (D ^ k)`, there exists a homogeneous ideal `J ⊆ P_{n,m}` with
`d(I, J) < ε`?
-/

namespace OMA.S_mo_476245

/-- Multi-indices `α ∈ ℕⁿ` of total degree `< m`. -/
abbrev Monom (n m : ℕ) : Type :=
  {α : Fin n → Fin m // ∑ i, (α i).val < m}

/-- The ring `P_{n,m} = ℝ[X₁, ..., Xₙ] / (X^α : |α| = m)` equipped with the `ℓ₂` norm
on monomial coefficients. -/
abbrev TruncPoly (n m : ℕ) : Type :=
  EuclideanSpace ℝ (Monom n m)

/-- Truncated polynomial multiplication in `P_{n,m}`. -/
noncomputable def truncMul {n m : ℕ} (p q : TruncPoly n m) : TruncPoly n m :=
  (EuclideanSpace.equiv (Monom n m) ℝ).symm fun γ =>
    ∑ α : Monom n m, ∑ β : Monom n m,
      if ∀ i : Fin n, (α.1 i).val + (β.1 i).val = (γ.1 i).val then p α * q β else 0

/-- The degree-`d` homogeneous component of `p ∈ P_{n,m}`. -/
noncomputable def homogPart {n m : ℕ} (d : ℕ) (p : TruncPoly n m) : TruncPoly n m :=
  (EuclideanSpace.equiv (Monom n m) ℝ).symm fun α =>
    if ∑ i : Fin n, (α.1 i).val = d then p α else 0

/-- A subspace `V ⊆ P_{n,m}` is an ideal if it is closed under truncated multiplication. -/
def IsTruncIdeal {n m : ℕ} (I : Submodule ℝ (TruncPoly n m)) : Prop :=
  ∀ p ∈ I, ∀ q : TruncPoly n m, truncMul p q ∈ I

/-- A subspace `V ⊆ P_{n,m}` is homogeneous if it contains the homogeneous components of all
its elements. -/
def IsHomogeneous {n m : ℕ} (V : Submodule ℝ (TruncPoly n m)) : Prop :=
  ∀ p ∈ V, ∀ d : ℕ, homogPart d p ∈ V

/-- Hausdorff distance between the unit-ball slices `V ∩ B` and `W ∩ B`. -/
noncomputable def grassmannDist {n m : ℕ} (V W : Submodule ℝ (TruncPoly n m)) : ℝ :=
  Metric.hausdorffDist
    ((V : Set (TruncPoly n m)) ∩ Metric.closedBall 0 1)
    ((W : Set (TruncPoly n m)) ∩ Metric.closedBall 0 1)

theorem main :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧
      ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
        let D := Fintype.card (Monom n m)
        ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
          ∀ (I V : Submodule ℝ (TruncPoly n m)),
            IsTruncIdeal I →
            IsHomogeneous V →
            grassmannDist I V < A * ε ^ (D ^ k) →
            ∃ J : Submodule ℝ (TruncPoly n m),
              IsTruncIdeal J ∧ IsHomogeneous J ∧ grassmannDist I J < ε := by
  sorry

end OMA.S_mo_476245
