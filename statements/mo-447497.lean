import Mathlib

/-!
# Endomorphisms of the multiplicative group over a non-reduced complex analytic space

Source: https://mathoverflow.net/questions/447497

Martin Orr asks whether the reduction map from the endomorphisms of the complex analytic
multiplicative group over the infinitesimal base ℂ[X]/(X^(n+1)) to the endomorphisms over
the reduced point is injective.

Formalization notes:
* A morphism over the base is specified by the pullback of the target coordinate on ℂˣ.
  Its global sections are truncated polynomials in X with holomorphic coefficients on ℂˣ.
* The coefficient family is indexed by naturals. Only indices at most n and nonzero
  complex inputs represent the section.
* Multiplicativity is coefficientwise convolution. In each positive degree the two
  endpoint terms are displayed separately, with the strictly intermediate terms summed.
  The equations at the input 1 express preservation of the identity. Multiplicativity
  at z and z⁻¹ ensures that the pullback coordinate is invertible.
* Reduction to the point sets X to zero. Thus main asserts that two endomorphisms with
  equal constant coefficients agree in each retained degree at every point of ℂˣ.
  A disproof would give two distinct endomorphisms with the same reduction.
-/

namespace OMA.S_mo_447497

def IsEndomorphism (n : ℕ) (f : ℕ → ℂ → ℂ) : Prop :=
  (∀ k ≤ n, AnalyticOnNhd ℂ (f k) ({0}ᶜ : Set ℂ)) ∧
  f 0 1 = 1 ∧
  (∀ k, 0 < k → k ≤ n → f k 1 = 0) ∧
  (∀ z w : ℂ, z ≠ 0 → w ≠ 0 → f 0 (z * w) = f 0 z * f 0 w) ∧
  (∀ k, 0 < k → k ≤ n → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
    f k (z * w) =
      f 0 z * f k w + f k z * f 0 w +
        ∑ j ∈ Finset.Ioo 0 k, f j z * f (k - j) w)

theorem main : ∀ (n : ℕ) (f g : ℕ → ℂ → ℂ),
    IsEndomorphism n f → IsEndomorphism n g →
    (∀ z : ℂ, z ≠ 0 → f 0 z = g 0 z) →
    ∀ k ≤ n, ∀ z : ℂ, z ≠ 0 → f k z = g k z := by
  sorry

end OMA.S_mo_447497
