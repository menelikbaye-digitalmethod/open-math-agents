import Mathlib
/-! # Definition of Clifford super-connections
https://mathoverflow.net/questions/458870

This is the algebraic core of the question.  There are two gradings in the
usual notation: the involution on the Clifford algebra (recorded by `q` on
the operator algebra), and exterior form degree (recorded by `k`).  The
Clifford generator is internally odd, but the defining bracket below is the
ordinary commutator.  The sign in the extension to forms is instead the
exterior-degree sign.
-/
namespace OMA.S_mo_458870
open TensorProduct
 theorem main : ∀ {R V F T : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup F] [Module R F] [Ring T] (Q : QuadraticForm R V)
    (c : CliffordAlgebra Q →+* T) (e : ExteriorAlgebra R F →+* T)
    (q : T ≃+* T) (A : T) (N : CliffordAlgebra Q →+ T)
    (d : ExteriorAlgebra R F →+ T)
    (b L : ∀ k : ℕ, (ExteriorAlgebra.exteriorPower R k F ⊗[R] CliffordAlgebra Q) →+ T),
    (∀ y, q (q y) = y) → q A = -A →
    (∀ a, q (c a) = c (CliffordAlgebra.involute a)) →
    (∀ r, c (algebraMap R _ r) = e (algebraMap R _ r)) →
    (∀ r, N (algebraMap R _ r) = d (algebraMap R _ r)) →
    (∀ x y, N (x*y) = N x*c y + c x*N y) →
    (∀ k (w : ExteriorAlgebra.exteriorPower R k F),
      A*e w-(-1:T)^k*e w*A = d w) →
    (∀ k w a, b k (w ⊗ₜ[R] a) = e w*c a) →
    (∀ k w a, L k (w ⊗ₜ[R] a) = d w*c a + (-1:T)^k*e w*N a) →
    (∀ v, A*c (CliffordAlgebra.ι Q v)-c (CliffordAlgebra.ι Q v)*A = N (CliffordAlgebra.ι Q v)) →
    (q A = -A ∧
      (∀ v, q (c (CliffordAlgebra.ι Q v)) = -c (CliffordAlgebra.ι Q v)) ∧
      (∀ a, A*c a-c a*A = N a) ∧
      (∀ k x, A*b k x-(-1:T)^k*b k x*A = L k x) ) := by sorry
end OMA.S_mo_458870
