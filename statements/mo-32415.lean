import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.Order.Atoms

/-!
# Maximal ideal that annihilates the entire ring

Source: https://mathoverflow.net/questions/32415

Does there exist an associative (non-unital) ring `R` with a nonzero maximal two-sided ideal `M`
such that `R^2 = R` and `M * R = R * M = 0`?

Conventions:
* `R` is formalized as a `NonUnitalRing` (associative ring without multiplicative identity).
* `M : TwoSidedIdeal R` is a two-sided ideal of `R`. Nonzero is `M ≠ ⊥`, and maximal is
  `IsCoatom M` (i.e., `M ≠ ⊤` and there is no two-sided ideal strictly between `M` and `⊤`).
* `R^2 = R` means every element of `R` is a finite sum of products `a * b` with `a, b : R`,
  expressed as `AddSubgroup.closure { z : R | ∃ a b : R, z = a * b } = ⊤`.
* `M * R = R * M = 0` is expressed as `∀ m ∈ M, ∀ r : R, m * r = 0 ∧ r * m = 0`.
-/

namespace OMA.S_mo_32415

/-- Does there exist an associative non-unital ring `R` with a nonzero maximal two-sided ideal `M`
such that `R^2 = R` and `M * R = R * M = 0`? -/
theorem main :
    ∃ (R : Type) (_ : NonUnitalRing R) (M : TwoSidedIdeal R),
      M ≠ ⊥ ∧
      IsCoatom M ∧
      AddSubgroup.closure { z : R | ∃ a b : R, z = a * b } = ⊤ ∧
      (∀ m ∈ M, ∀ r : R, m * r = 0 ∧ r * m = 0) := by
  sorry

end OMA.S_mo_32415
