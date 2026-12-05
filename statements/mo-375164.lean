import Mathlib

namespace OMA.S_mo_375164

/-- The matrix Möbius function `f(X) = B⁻¹ (X - A) (D B⁻¹ (X - A) + C)⁻¹`. -/
noncomputable def mobius {n : ℕ} (A B C D X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  B⁻¹ * (X - A) * (D * B⁻¹ * (X - A) + C)⁻¹

/-- Domain condition for `mobius A B C D` at `X`: the denominator `D B⁻¹ (X - A) + C` is
invertible. -/
def InDomain {n : ℕ} (A B C D X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnit (D * B⁻¹ * (X - A) + C)

/-- Minimum number of input-output pairs `(X_i, f(X_i))` needed to determine a matrix Möbius
function on `ℂ^{n × n}`: `3` for `n = 1` and `5` for `n ≥ 2`. -/
def minPoints (n : ℕ) : ℕ :=
  if n = 1 then 3 else 5

/-- Complete answer to MO 375164 for every `n ≥ 1`:
1. (Sufficiency & linear reconstruction) For any `A, B, C, D ∈ ℂ^{n × n}` with `B, C` invertible,
   there exist `k = minPoints n` (`3` for `n = 1`, `5` for `n ≥ 2`) points `X_i` in the domain
   such that the homogeneous linear system `f(X_i) (R X_i + S) = P X_i + Q` has a one-dimensional
   solution space spanned by `(B⁻¹, -(B⁻¹ A), D B⁻¹, C - D B⁻¹ A)` — hence any nonzero solution
   `(P, Q, R, S)` reconstructs `f(X) = (P X + Q) (R X + S)⁻¹` at every point `X` in the domain.
2. (Strict minimality) For any `A, B, C, D` with `B, C` invertible and ANY `minPoints n - 1`
   points `X_i` in the domain (`2` for `n = 1`, `4` for `n ≥ 2`), there exists another quadruple
   `(A', B', C', D')` with `B', C'` invertible that agrees with `f` at all `X_i` yet differs from
   `f` at some point `X0` in their common domain. -/
theorem main : ∀ {n : ℕ}, 1 ≤ n →
    ∀ (A B C D : Matrix (Fin n) (Fin n) ℂ), IsUnit B → IsUnit C →
      (∃ X : Fin (minPoints n) → Matrix (Fin n) (Fin n) ℂ,
        (∀ i, InDomain A B C D (X i)) ∧
        (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
          (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
          ∃ c : ℂ, P = c • B⁻¹ ∧ Q = c • (-(B⁻¹ * A)) ∧
            R = c • (D * B⁻¹) ∧ S = c • (C - D * B⁻¹ * A)) ∧
        (∀ P Q R S : Matrix (Fin n) (Fin n) ℂ,
          (P ≠ 0 ∨ Q ≠ 0 ∨ R ≠ 0 ∨ S ≠ 0) →
          (∀ i, mobius A B C D (X i) * (R * X i + S) = P * X i + Q) →
          ∀ Z : Matrix (Fin n) (Fin n) ℂ, InDomain A B C D Z →
            IsUnit (R * Z + S) ∧ mobius A B C D Z = (P * Z + Q) * (R * Z + S)⁻¹)) ∧
      (∀ X : Fin (minPoints n - 1) → Matrix (Fin n) (Fin n) ℂ,
        (∀ i, InDomain A B C D (X i)) →
        ∃ A' B' C' D' : Matrix (Fin n) (Fin n) ℂ,
          IsUnit B' ∧ IsUnit C' ∧
          (∀ i, InDomain A' B' C' D' (X i) ∧
            mobius A' B' C' D' (X i) = mobius A B C D (X i)) ∧
          ∃ X0 : Matrix (Fin n) (Fin n) ℂ,
            InDomain A B C D X0 ∧ InDomain A' B' C' D' X0 ∧
            mobius A' B' C' D' X0 ≠ mobius A B C D X0) := by
  sorry

end OMA.S_mo_375164
