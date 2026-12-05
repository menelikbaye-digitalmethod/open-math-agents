import Mathlib

/-!
# Decomposing an endomorphism as a tensor product

Source: https://mathoverflow.net/questions/468831
Credit: @marcusbuffett
-/

namespace OMA.S_mo_468831

open scoped BigOperators

open Matrix MvPolynomial

abbrev Position (r s : ℕ) := Fin r × Fin s
abbrev Variables (r s : ℕ) := Sum (Position r s × Position r s) (Position r s × Position r s)

/-- Reordering the four indices turns a Kronecker product into an outer product. -/
def flatten {K : Type*} {r s : ℕ}
    (M : Matrix (Position r s) (Position r s) K)
    (i : Fin r × Fin r) (j : Fin s × Fin s) : K :=
  M (i.1, j.1) (i.2, j.2)

noncomputable def equations {K : Type*} [Field K] {r s : ℕ}
    (A : Matrix (Position r s) (Position r s) K) : Set (MvPolynomial (Variables r s) K) :=
  let P : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inl (i, j))
  let Q : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inr (i, j))
  let F := flatten (Q * A.map C * P)
  {p | (∃ i j, p = (P * Q - 1) i j) ∨ (∃ i j, p = (Q * P - 1) i j) ∨
    ∃ i i' j j', p = F i j * F i' j' - F i j' * F i' j}

/-- For each factorization of the dimension, test the change-of-basis equations
and the two-by-two minors of the reshuffled matrix. Over an algebraically
closed field the test is ideal properness, so it can be implemented with a
Gröbner basis. -/
theorem main : ∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    {r s : ℕ} (e : Fin n ≃ Position r s), 1 < r → 1 < s →
    let A' := Matrix.reindex e e A
    let splits := ∃ P : (Matrix (Position r s) (Position r s) K)ˣ,
      ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
        ∀ i j, flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j = B i.1 i.2 * D j.1 j.2
    (splits ↔ (zeroLocus K (Ideal.span (equations A'))).Nonempty) ∧
    (∀ [IsAlgClosed K], splits ↔ Ideal.span (equations A') ≠ ⊤) := by
  sorry

end OMA.S_mo_468831
