import Mathlib
/-! # Maximal algebraic sub-groupoids
Source: https://mathoverflow.net/questions/54600

Test the proposed openness property on the one-object affine category with
object scheme Spec ℤ and arrow monoid the countable product of multiplicative
affine lines. On affine test schemes its arrows are sequences in the test
ring, with pointwise multiplication; the sequence attached to a point of the
polynomial spectrum is given by its values on the variables. An affine arrow
map represents the maximal subgroupoid exactly when on test rings it embeds
the represented points with image the invertible arrows.
-/
namespace OMA.S_mo_54600
abbrev A := MvPolynomial ℕ ℤ

theorem main : ∀ (L : Type) [CommRing L] (j : A →+* L),
    (∀ (B : Type) [CommRing B], Function.Injective (fun g : L →+* B => g.comp j) ∧
      ∀ f : A →+* B, (∃ g : L →+* B, g.comp j = f) ↔ IsUnit (fun i : ℕ => f (MvPolynomial.X i))) →
    IsOpenMap (PrimeSpectrum.comap j) := by sorry
end OMA.S_mo_54600
