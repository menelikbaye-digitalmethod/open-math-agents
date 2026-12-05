import Mathlib

/-!
# Size of the orbit of a dense set

Source: https://mathoverflow.net/questions/341502
Credit: @Aryan-Poonacha

The source fixes a separable Banach space X, an injective continuous non-affine map φ : X → X
and a dense G_δ set A in X, with orb(φ, a) = {φ^n(a)}, n ∈ ℕ, and orb(φ, A) the union of the
orb(φ, a) over a ∈ A. Its first specific ask: if μ is a non-atomic and strictly positive Borel
measure on X, then is orb(φ, A) of full μ-measure? `main` states this claim for all such X, φ,
A and μ. The answer on the page says the answer is negative, so the claim is false and the
proof is a disproof.

Left out: the source's two further asks, whether orb(φ, A) is Haar-null and whether it covers
X - E for a finite-dimensional subspace E, and the open-ended How big can orb(φ, A) be.

Reading choices:
- Banach spaces are real. X ranges over all separable real Banach spaces, as the source writes;
  the source does not ask for infinite dimension. The answer's construction (φ keeps f(x) fixed
  for a nonzero functional f, and A = f⁻¹(G) for a dense G_δ set G in ℝ) needs only dimension
  at least 2.
- ℕ contains 0, so A lies inside orb(φ, A). With this reading the orbit is the larger of the
  two, so the claim is the weaker one, and its failure gives the failure for the reading n ≥ 1.
- Non-affine means that φ agrees with no affine map X →ᵃ[ℝ] X. Non-atomic means that every
  singleton is μ-null; strictly positive means that every nonempty open set has positive
  measure; Borel means that the measurable sets of X are its Borel sets. Full measure means
  that the complement is μ-null.
-/

namespace OMA.S_mo_341502

open Function Set MeasureTheory TopologicalSpace

/-- The orbit orb(φ, A) of the source: the union over a ∈ A of {φ^n(a) : n ∈ ℕ}. -/
def orb {X : Type*} (φ : X → X) (A : Set X) : Set X :=
  ⋃ a ∈ A, Set.range (fun n : ℕ => φ^[n] a)

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
      [MeasurableSpace X] [BorelSpace X] (φ : X → X),
      Injective φ → Continuous φ → (¬ ∃ g : X →ᵃ[ℝ] X, ∀ x, φ x = g x) →
      ∀ A : Set X, Dense A → IsGδ A →
      ∀ μ : Measure X, (∀ x : X, μ {x} = 0) → (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) →
      μ (orb φ A)ᶜ = 0 := by
  sorry

end OMA.S_mo_341502
