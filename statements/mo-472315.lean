import Mathlib

namespace OMA.S_mo_472315

/-- The `i`-th Betti number of a module `M` over a local ring `(R, m, k)`, defined as the
`R`-module length (equivalently `k`-vector space dimension) of `Tor_i^R(M, k)`. -/
noncomputable def betti (R : Type) [CommRing R] [IsLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) : ℕ∞ :=
  Module.length R
    (((CategoryTheory.Tor (ModuleCat.{0} R) i).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R)))

/-- Let `N` be a module of finite length over a regular local ring `R` of characteristic `0`,
and let `M` fit into a short exact sequence `0 → N^a → M → N^b → 0` for positive integers `a, b`.
Is it true that `∑' i, β_i^R(M) ≥ ∑' i, β_i^R(N)`? -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] [CharZero R]
      (N : Type) [AddCommGroup N] [Module R N]
      (M : Type) [AddCommGroup M] [Module R M]
      (a b : ℕ), 0 < a → 0 < b →
      IsFiniteLength R N →
      ∀ (f : (Fin a → N) →ₗ[R] M) (g : M →ₗ[R] (Fin b → N)),
        Function.Injective f →
        Function.Surjective g →
        Function.Exact f g →
        (∑' i : ℕ, betti R N i) ≤ (∑' i : ℕ, betti R M i) := by
  sorry

end OMA.S_mo_472315
