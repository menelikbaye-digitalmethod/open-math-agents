import Mathlib

/-!
# A sufficient condition for preservation of the reflection positivity cone

Source: https://mathoverflow.net/questions/503899
Credit: @harryxo

Question 2 asks for additional hypotheses on a unital completely positive map that
ensure preservation of the Osterwalder–Schrader reflection positivity cone.
Here the map is a finite convex combination of continuous unital star-algebra
endomorphisms, each preserving the left subalgebra and commuting with reflection
on that subalgebra.

Formalization notes:
* The real scalar action models both linear and conjugate-linear reflections on a
  complex algebra after restriction of scalars. The reflection is a real-linear involution.
* The additive closure of the mirror squares consists of their finite sums, including
  the empty sum. The reflection positivity cone is its norm closure.
* The sum in the conclusion is the image under the candidate map. Nonnegative weights
  summing to one express the convex combination.
-/

namespace OMA.S_mo_503899

/-- The reflection positivity cone, defined by norm closure of finite sums of mirror squares. -/
def reflectionCone {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A) : Set A :=
  closure (AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} : Set A)

theorem main :
    ∀ (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
      (θ : A →ₗ[ℝ] A) (L : Subalgebra ℝ A),
      Function.Involutive θ →
      ∀ (ι : Type*) [Fintype ι] (K : ι → A →⋆ₐ[ℝ] A) (w : ι → ℝ),
        (∀ i, Continuous (K i)) →
        (∀ i z, z ∈ L → K i z ∈ L) →
        (∀ i z, z ∈ L → K i (θ z) = θ (K i z)) →
        (∀ i, 0 ≤ w i) →
        (∑ i, w i) = 1 →
        ∀ x ∈ reflectionCone θ L, (∑ i, w i • K i x) ∈ reflectionCone θ L := by
  sorry

end OMA.S_mo_503899
