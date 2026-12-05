import Mathlib

/-! Source: https://mathoverflow.net/questions/403284 -/

namespace OMA.S_mo_403284

/-- Every nonconstant polynomial admits a polynomial substitution making it
geometrically reducible. Thus neither practical irreducibility nor its
algebraic version holds on any nonempty open locus of positive-degree
polynomials. -/
theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (_ : 2 ≤ n)
    (f : MvPolynomial (Fin n) K),
    (∀ c : K, f ≠ MvPolynomial.C c) →
      ∃ u : Fin n → MvPolynomial (Fin n) K,
        let v := MvPolynomial.map (algebraMap K (AlgebraicClosure K))
          (MvPolynomial.eval₂Hom MvPolynomial.C u f)
        v ≠ 0 ∧ ¬ IsUnit v ∧ ¬ Irreducible v := by sorry

end OMA.S_mo_403284
