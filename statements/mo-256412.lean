import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Uniform filtration bounds for preimages of bounded degree

Source: https://mathoverflow.net/questions/256412 (Theo Johnson-Freyd).
Credit: @davidNbreslauer

For an increasing exhaustive filtration, Noetherianity of its individual
slices over a scalar ring guarantees a uniform lift bound. For multiplication
by a fixed element of a noncommutative algebra, one may take any scalar ring
over which that multiplication is linear. Finite-dimensional slices over
the base field are a special case.

The second assertion exhibits a multiplicative filtration on the Noetherian
polynomial ring Q[t][s], viewed as its cyclic regular module. Degree zero
consists of the rational scalars, yet the fixed multiplier s has right-hand
sides of filtration at most one with unbounded minimal solution filtration.
-/

namespace OMA.S_mo_256412

abbrev PlaneRing := Polynomial (Polynomial ℚ)

theorem main :
    (∀ (K M : Type) [Ring K] [AddCommGroup M] [Module K M]
      (F : ℕ → Submodule K M), Monotone F → (∀ x : M, ∃ i, x ∈ F i) →
      (∀ i, IsNoetherian K (F i)) → ∀ φ : M →ₗ[K] M, ∀ i, ∃ j,
        ∀ m ∈ F i, (∃ x, φ x = m) → ∃ x ∈ F j, φ x = m) ∧
    (IsNoetherianRing PlaneRing ∧ Module.Finite PlaneRing PlaneRing ∧
      ∃ F : ℕ → Submodule ℚ PlaneRing,
        Monotone F ∧ (∀ x : PlaneRing, ∃ i, x ∈ F i) ∧
        (∀ x : PlaneRing, x ∈ F 0 ↔ ∃ c : ℚ, x = Polynomial.C (Polynomial.C c)) ∧
        (∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
        ∀ j, ∃ m ∈ F 1, (∃ x : PlaneRing, Polynomial.X * x = m) ∧
          ∀ x ∈ F j, Polynomial.X * x ≠ m) := by
  sorry

end OMA.S_mo_256412
