import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MvPolynomial.Eval

namespace OMA.S_arxiv_1804_03165

open Finset MvPolynomial
open scoped BigOperators

/-- The basepoint substitution of Definition 2.5, including coincident basepoints. -/
noncomputable def specialize {I : Type*} (a b : Equiv.Perm I) (n : ℕ) :
    MvPolynomial (I ⊕ I) ℚ →+* MvPolynomial I ℚ :=
  eval₂Hom C (Sum.elim X (fun i =>
    ∑ j ∈ range n, X (a i) ^ j * X (b i) ^ (n - 1 - j)))

/-- Dowlin, Lemma 2.6. The curvature formula of Lemma 2.4 is the input
from the Heegaard diagram. The specialized differential squares to zero. -/
theorem main : ∀ {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (a b : Equiv.Perm I) (n : ℕ)
    (d : Matrix G G (MvPolynomial (I ⊕ I) ℚ))
    (curvature : d * d = Matrix.scalar G
      (∑ i : I, (X (Sum.inl (a i)) - X (Sum.inl (b i))) * X (Sum.inr i))),
    d.map (specialize a b n) * d.map (specialize a b n) = 0 := by
  sorry

end OMA.S_arxiv_1804_03165
