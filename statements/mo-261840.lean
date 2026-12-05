import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Hironaka decomposition over ℤ?

Source: https://mathoverflow.net/questions/261840

Let A be a finitely generated nonnegatively graded commutative algebra over the
integers, free as an abelian group, whose degree-zero part is the image of the
injective structure map. Let θ₁, …, θₙ be homogeneous elements of positive
degree, where dim A = n + 1, and suppose A is module-finite over ℤ[θ₁, …, θₙ].
The claim is that A is Cohen–Macaulay if and only if A is free over that subalgebra.

Cohen–Macaulayness uses regular sequences of length equal to the
local Krull dimension in the maximal ideal of each localization at a maximal ideal.
-/

namespace OMA.S_mo_261840

open RingTheory.Sequence

/-- The maximal-ideal formulation of Cohen–Macaulayness for a Noetherian ring. -/
def IsCohenMacaulay (A : Type*) [CommRing A] : Prop :=
  ∀ (p : Ideal A) [p.IsMaximal],
    ∃ rs : List (Localization.AtPrime p),
      (rs.length : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime p) ∧
      (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p)) ∧
      IsRegular (Localization.AtPrime p) rs

theorem main :
    ∀ (A : Type*) [CommRing A] [Algebra.FiniteType ℤ A]
      [Module.Free ℤ A] (G : ℕ → Submodule ℤ A) [GradedAlgebra G],
      Function.Injective (algebraMap ℤ A) →
      Set.range (algebraMap ℤ A) = (G 0 : Set A) →
      ∀ (n : ℕ), ringKrullDim A = (n : WithBot ℕ∞) + 1 →
        ∀ (θ : Fin n → A),
          (∀ i, ∃ d : ℕ, 0 < d ∧ θ i ∈ G d) →
          Module.Finite (Algebra.adjoin ℤ (Set.range θ)) A →
          (IsCohenMacaulay A ↔ Module.Free (Algebra.adjoin ℤ (Set.range θ)) A) := by
  sorry

end OMA.S_mo_261840
