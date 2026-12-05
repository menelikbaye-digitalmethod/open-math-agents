import Mathlib

/-! # The role of the Vandermonde determinant in representations of affine Lie algebras
Source: https://mathoverflow.net/questions/218117

The evaluation-surjectivity mechanism: for distinct nonzero parameters, the
Vandermonde determinant is nonzero and every tuple of Lie algebra elements is
realized by a polynomial loop of degree less than n. Polynomial loops are in
particular Laurent polynomial loops, so this proves surjectivity of simultaneous
loop evaluation. Taking a tuple supported at one point isolates that evaluation
factor; thus an evaluation representation has the same invariant subspaces as
the action of the direct sum of the factors. This is the role of the determinant,
not a claim to classify all affine representations.
-/
namespace OMA.S_mo_218117

theorem main :
    ∀ (K : Type) [Field K] (g : Type) [LieRing g] [LieAlgebra K g]
      (n : ℕ) (a : Fin n → K),
      Function.Injective a → (∀ i, a i ≠ 0) →
      (Matrix.vandermonde a).det ≠ 0 ∧
      Function.Surjective (fun (c : Fin n → g) (i : Fin n) =>
        ∑ k : Fin n, (a i ^ (k : ℕ)) • c k) := by
  sorry

end OMA.S_mo_218117
