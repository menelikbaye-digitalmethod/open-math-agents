import Mathlib

/-! # Finite commutative group schemes whose exponent coincides with its rank
https://mathoverflow.net/questions/414381
-/

namespace OMA.S_mo_414381

/-- The split diagonalizable group scheme with character group `M` has functor of
points `R ↦ (M →* Rˣ)` and coordinate algebra `k[M]`. Here `KilledBy` says that
multiplication by `n` is zero as a morphism, tested on all algebras of `k`. -/
def KilledBy (k M : Type) [Field k] [CommGroup M] (n : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (χ : M →* Rˣ), χ ^ n = 1

/-- For finite split diagonalizable group schemes over a field, the exponent
is the rank if and only if the character group is cyclic. -/
theorem main : ∀ (k M : Type) [Field k] [CommGroup M] [Fintype M],
    let r := Module.finrank k (MonoidAlgebra k M)
    (0 < r ∧ KilledBy k M r ∧ ∀ n : ℕ, 0 < n → KilledBy k M n → r ≤ n) ↔
      IsCyclic M := by sorry

end OMA.S_mo_414381
