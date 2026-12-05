import Mathlib

/-! # Galois-action on spectral sequence
https://mathoverflow.net/questions/392856

Test the proposed coefficient-induced equivariance on the identity hypercover of
Spec L for a finite separable field extension L/k. Over an algebraic closure
K above k this is a split finite scheme: its components are indexed by
k-embeddings L → K, and an étale abelian sheaf is a family of abelian groups
on those components. In degree zero the action covering g must transport the
component groups isomorphically. We ask only for this necessary condition,
even allowing replacement of the coefficients by a stalkwise isomorphic family
(as for a Tate twist of geometric coefficients); no cocycle law is required.
-/
namespace OMA.S_mo_392856

theorem main : ∀ (k L K : Type) [Field k] [Field L] [Field K] [Algebra k L]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] [Algebra k K] [IsAlgClosure k K]
    (F : (L →ₐ[k] K) → AddCommGrpCat.{0}),
    ∃ T : (L →ₐ[k] K) → AddCommGrpCat.{0},
      (∀ x, Nonempty (F x ≃+ T x)) ∧
      ∀ (g : K ≃ₐ[k] K) x, Nonempty (T x ≃+ T (g.toAlgHom.comp x)) := by sorry

end OMA.S_mo_392856
