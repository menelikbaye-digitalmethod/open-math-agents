import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Annihilators of elements in symmetric algebras
Source: https://mathoverflow.net/questions/215519

For any commutative ring \(R\), any \(R\)-module \(M\), and any \(m \in M\), let
\(B = R[X_x \mid x \in M,\ x \ne m]\). Present the symmetric algebra using
\(B[T]\), with \(T\) representing \(m\). Write each module relation as
\(c_i + T d_i\), with \(c_i,d_i \in B\). The relations impose additivity and
compatibility with scalar multiplication on the generators.

The annihilator of \(m\) consists exactly of the images of sums
\(\sum_i b_i d_i\) over finite families of coefficients \(b_i \in B\) satisfying
\(\sum_i b_i c_i = 0\) in \(B\). The map from \(B\) to the symmetric algebra
sends each \(X_x\) to the canonical image of \(x\).
-/

namespace OMA.S_mo_215519

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The polynomial ring on module elements other than the distinguished element. -/
abbrev OtherPolynomials (m : M) := MvPolynomial {x : M // x ≠ m} R

/-- Indices for the additivity and scalar multiplication relations. -/
abbrev RelationIndex (M : Type*) := (M × M) ⊕ (R × M)

/-- The constant and linear coefficients of the generator representing \(x\) in \(B[T]\). -/
noncomputable def generator (m x : M) : OtherPolynomials R m × OtherPolynomials R m := by
  classical
  exact if h : x = m then (0, 1) else (MvPolynomial.X ⟨x, h⟩, 0)

/-- The constant and linear coefficients of a relation in \(B[T]\). -/
noncomputable def relation (m : M) :
    RelationIndex R M → OtherPolynomials R m × OtherPolynomials R m
  | .inl (x, y) => generator R m (x + y) - generator R m x - generator R m y
  | .inr (r, x) =>
    let g := generator R m x
    generator R m (r • x) - (MvPolynomial.C r * g.1, MvPolynomial.C r * g.2)

/-- Evaluate the variables indexed by elements other than `m` in the symmetric algebra. -/
noncomputable def evaluate (m : M) : OtherPolynomials R m →ₐ[R] SymmetricAlgebra R M :=
  MvPolynomial.aeval fun x => SymmetricAlgebra.ι R M x.1

theorem main :
    ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
      (m : M) (a : SymmetricAlgebra R M),
      a * SymmetricAlgebra.ι R M m = 0 ↔
        ∃ (s : Finset (RelationIndex R M)) (b : RelationIndex R M → OtherPolynomials R m),
          (∑ i ∈ s, b i * (relation R m i).1) = 0 ∧
          a = evaluate R m (∑ i ∈ s, b i * (relation R m i).2) := by sorry

end OMA.S_mo_215519
