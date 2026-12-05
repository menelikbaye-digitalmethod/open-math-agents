import Mathlib
/-! # Short exact sequences in p-group algebras
https://mathoverflow.net/questions/259096
The input is a nonzero self-Ext class in its presentation description: a syzygy map not extendible to the presenting module. This explicit construction works over any ring.
-/
namespace OMA.S_mo_259096
variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
def relations (q : P →ₗ[R] M) (f : q.ker →ₗ[R] M) : Submodule R (M × P) := LinearMap.range ((-f).prod q.ker.subtype)
theorem main : ∀ (q : P →ₗ[R] M), Function.Surjective q → ∀ (f : q.ker →ₗ[R] M),
    (¬ ∃ g : P →ₗ[R] M, g.comp q.ker.subtype = f) →
    let S := relations q f
    let i := S.mkQ.comp (LinearMap.inl R M P)
    ∃ d : ((M × P) ⧸ S) →ₗ[R] M, (∀ m p, d (S.mkQ (m,p)) = q p) ∧ Function.Injective i ∧ LinearMap.range i = d.ker ∧ Function.Surjective d ∧ ¬ ∃ r : ((M × P) ⧸ S) →ₗ[R] M, r.comp i = LinearMap.id := by sorry
end OMA.S_mo_259096
