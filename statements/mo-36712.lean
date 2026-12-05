import Mathlib

/-!
# The fixed-point obstruction for a conjugate character quotient

Source: https://mathoverflow.net/questions/36712

Apply this criterion to the profinite abelianization for finite-order
Galois characters. A character factors through the difference map
a ↦ c(a)/a exactly when it is trivial on its kernel, the fixed subgroup.
The induced character on the compact image has open kernel and extends
through a finite abelian quotient, since roots of unity form a divisible
group. An open kernel on a compact group gives finite image.
-/

namespace OMA.S_mo_36712

abbrev Roots := (AlgebraicClosure ℚ)ˣ

theorem main :
    ∀ (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
      (c : A ≃* A), Continuous c → Function.Involutive c →
      ∀ χ : A →* Roots, IsOpen (χ.ker : Set A) →
        ((∃ ψ : A →* Roots, IsOpen (ψ.ker : Set A) ∧
            ∀ a, χ a = ψ (c a) / ψ a) ↔
          ∀ a, c a = a → χ a = 1) := by
  sorry

end OMA.S_mo_36712
