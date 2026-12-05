import Mathlib.Analysis.Matrix.Order

/-!
# Solvability of a matrix equation with inverse square roots

Source: https://mathoverflow.net/questions/259828/on-the-solvability-of-a-matrix-equation
Question by Ludwig (2017, CC BY-SA 3.0), including the added condition
that Q lies in the range of A ↦ ∑ i, C i * A * (C i)ᵀ.

Injectivity of each multiplication map expresses full column rank. The
surjectivity condition expresses that the ranges of all the C i span the
ambient space. CFC.sqrt is the principal positive semidefinite matrix
square root. All dimensions and the number of summands are positive.
-/

open scoped MatrixOrder

namespace OMA.S_mo_259828

noncomputable def summand {n m : ℕ}
    (C : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let R := (CFC.sqrt (C.transpose * X * C))⁻¹
  C * R * P * R * C.transpose

theorem main :
    ∀ (N n m : ℕ), 0 < N → 0 < n → 0 < m →
      ∀ (C : Fin N → Matrix (Fin n) (Fin m) ℝ)
        (P : Fin N → Matrix (Fin m) (Fin m) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ),
        (∀ i, Function.Injective (C i).mulVec) →
        Function.Surjective (fun v : Fin N → Fin m → ℝ => ∑ i, (C i).mulVec (v i)) →
        (∀ i, (P i).PosDef) → Q.PosDef →
        (∃ A : Matrix (Fin m) (Fin m) ℝ, ∑ i, C i * A * (C i).transpose = Q) →
        ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧
          ∑ i, summand (C i) (P i) X = Q := by
  sorry

end OMA.S_mo_259828
