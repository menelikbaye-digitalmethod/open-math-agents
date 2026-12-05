import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Finiteness questions for enveloping algebras

Source: https://mathoverflow.net/questions/338495

The two assertions range over all Lie algebras over characteristic-zero fields. Left
coherence means that every map from a finite free left module to the ring has finitely
generated kernel. Perfectness means admitting a finite resolution by finitely generated
projective left modules. The inductive definition expresses this by successively taking
kernels of surjections from finitely generated projectives, with a finitely generated
projective module as the final kernel. The target is lifted to a universe containing both
its carrier and the ring, which can hold every finitely generated projective in the resolution.
-/

namespace OMA.S_mo_338495

universe u v w

/-- Left coherence in terms of kernels of maps to the left regular module. -/
def LeftCoherent (A : Type*) [Ring A] : Prop :=
  ∀ (n : ℕ) (f : (Fin n → A) →ₗ[A] A), (LinearMap.ker f).FG

/-- A bounded resolution in a fixed module universe. -/
inductive FiniteProjectiveResolution (A : Type u) [Ring A] : ModuleCat.{w} A → Prop where
  | projective (M : ModuleCat.{w} A) :
      Module.Finite A M → Module.Projective A M → FiniteProjectiveResolution A M
  | step (M P : ModuleCat.{w} A) (f : P →ₗ[A] M) :
      Module.Finite A P → Module.Projective A P → Function.Surjective f →
      FiniteProjectiveResolution A (ModuleCat.of A (LinearMap.ker f)) →
        FiniteProjectiveResolution A M

/-- A bounded resolution by finitely generated projective left modules. -/
def Perfect (A : Type u) [Ring A] (M : ModuleCat.{w} A) : Prop :=
  FiniteProjectiveResolution A (ModuleCat.of A (ULift.{u} M))

/-- The universal left-coherence assertion. -/
def CoherenceQuestion : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g],
    LeftCoherent (UniversalEnvelopingAlgebra k g)

/-- The universal perfectness assertion for finitely presented modules. -/
def PerfectionQuestion : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
    (M : ModuleCat.{w} (UniversalEnvelopingAlgebra k g)),
    Module.FinitePresentation (UniversalEnvelopingAlgebra k g) M →
      Perfect (UniversalEnvelopingAlgebra k g) M

/-- The two universal assertions about enveloping algebras. -/
theorem main : CoherenceQuestion.{u, v} ∧ PerfectionQuestion.{u, v, w} := by
  sorry

end OMA.S_mo_338495
