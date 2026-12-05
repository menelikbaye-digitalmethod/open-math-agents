import Mathlib

/-!
# Equivariance and trace product of the resolvent

Philippe Cassou-Noguès and Martin J. Taylor, *On the Quadratic Structure of
Torsors over Affine Group Schemes*, Definition 2.14, identities (12) and (13).
https://arxiv.org/abs/2509.04978

The coefficient of g in the resolvent of x is the translate of x by g⁻¹.
The involution inverts the group index and fixes the coefficients. The trace
of the generic G-Galois algebra is embedded in the coefficient ring. The
tensor product equivalence is the canonical splitting of this G-Galois algebra.
-/

namespace OMA.S_arxiv_2509_04978

open scoped TensorProduct

variable {G B : Type*} [Group G] [Fintype G] [CommRing B]

noncomputable def groupAlgebraElement (a : G → B) : MonoidAlgebra B G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm a)

noncomputable def resolvent [MulSemiringAction G B] (x : B) : MonoidAlgebra B G :=
  groupAlgebraElement (fun g : G => g⁻¹ • x)

noncomputable def reverseIndices (u : MonoidAlgebra B G) : MonoidAlgebra B G :=
  groupAlgebraElement (fun g : G => u.coeff g⁻¹)

theorem main : ∀ {K : Type*} [Field K] [Algebra K B] [Module.Finite K B]
    [Nontrivial B] [MulSemiringAction G B]
    (split : B ⊗[K] B ≃ₐ[B] (G → B)),
    (∀ (z : B) (g : G), split (1 ⊗ₜ[K] z) g = g • z) →
    ∀ x : B,
    (∀ h : G, resolvent (h • x) = MonoidAlgebra.of B G h * resolvent x) ∧
    resolvent x * reverseIndices (resolvent x) =
      groupAlgebraElement (fun g : G => algebraMap K B (Algebra.trace K B (x * (g • x)))) := by
  sorry

end OMA.S_arxiv_2509_04978
