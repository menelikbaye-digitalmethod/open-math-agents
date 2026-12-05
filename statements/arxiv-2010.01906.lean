import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Nilpotent.Basic

namespace OMA.S_arxiv_2010_01906

/-- The centralizer of A lies in the Levi summand, the kernel of the second projection. -/
def centralizerInLevi {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    (e : L ≃ₗ[K] M × W) (A : L) : Prop :=
  ∀ x : L, ⁅A, x⁆ = 0 → (e x).2 = 0

/-- Arinkin et al., Lemma 20.4.3, the four linear-algebraic conditions in the splitting
of the Lie algebra into a Levi and an invariant complement. The complement identifies
with the quotient by the Levi. S is the adjoint action of the semisimple part there,
and N is the commuting nilpotent part of the action. -/
theorem main : ∀ {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (A Ass : L) (D Dss : Module.End K M) (S N : Module.End K W),
    (∀ x : L, e ⁅A, x⁆ = (D (e x).1, (S + N) (e x).2)) →
    (∀ x : L, e ⁅Ass, x⁆ = (Dss (e x).1, S (e x).2)) →
    Commute N S → IsNilpotent N →
      (centralizerInLevi e A ↔ IsUnit (S + N)) ∧
      (IsUnit (S + N) ↔ IsUnit S) ∧
      (IsUnit S ↔ centralizerInLevi e Ass) := by sorry

end OMA.S_arxiv_2010_01906
