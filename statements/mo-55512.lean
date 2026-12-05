import Mathlib

/-!
# Are there finitely many indefinite generalized Cartan matrices?

Source: https://mathoverflow.net/questions/55512

Question (MathOverflow 55512). A generalized Cartan matrix (GCM) is a square integer matrix
`A = (a_ij)` with `a_ii = 2`, `a_ij ≤ 0` for `i ≠ j`, and `a_ij = 0 ↔ a_ji = 0`. Indecomposable
GCMs are of finite, affine or indefinite type. Among the asker's numbered questions:
[1] Is the number of indefinite GCMs (not finite, not affine, but symmetrizable) finite?

`main` states that this number is finite: only finitely many indecomposable symmetrizable GCMs
(of any size) are of neither finite nor affine type.

Conventions:
* The types follow Kac, *Infinite dimensional Lie algebras*, Corollary 4.3: an indecomposable
  GCM `A` is of finite type iff `A u > 0` for some `u > 0`, and of affine type iff `A u = 0`
  for some `u > 0` (vectors with rational entries, inequalities entrywise).
* `A` is indecomposable if there is no splitting of the index set into two nonempty parts
  `S`, `Sᶜ` with `a_ij = 0` for all `i ∈ S`, `j ∉ S`.
* `A` is symmetrizable if `d_i a_ij = d_j a_ji` for some positive rationals `d_i`.
* GCMs of all sizes are collected as pairs `⟨n, A⟩` with `A : Matrix (Fin n) (Fin n) ℤ`.
-/

namespace OMA.S_mo_55512

/-- `A` is a generalized Cartan matrix. -/
def IsGCM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 ↔ A j i = 0)

/-- `A` is indecomposable. -/
def Indecomposable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ¬ ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, A i j = 0

/-- `A` is symmetrizable. -/
def Symmetrizable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ d : Fin n → ℚ, (∀ i, 0 < d i) ∧ ∀ i j, d i * A i j = d j * A j i

/-- `A` is of finite type: `A u > 0` for some `u > 0`. -/
def FiniteType {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ u : Fin n → ℚ, (∀ i, 0 < u i) ∧ ∀ i, 0 < ∑ j, (A i j : ℚ) * u j

/-- `A` is of affine type: `A u = 0` for some `u > 0`. -/
def AffineType {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ u : Fin n → ℚ, (∀ i, 0 < u i) ∧ ∀ i, ∑ j, (A i j : ℚ) * u j = 0

/-- There are only finitely many indecomposable symmetrizable GCMs that are neither of finite
nor of affine type. -/
theorem main :
    {A : Σ n : ℕ, Matrix (Fin n) (Fin n) ℤ |
      IsGCM A.2 ∧ Indecomposable A.2 ∧ Symmetrizable A.2 ∧
        ¬ FiniteType A.2 ∧ ¬ AffineType A.2}.Finite := by
  sorry

end OMA.S_mo_55512
