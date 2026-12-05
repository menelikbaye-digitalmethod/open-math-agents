import Mathlib

/-! # Group cohomology in dimension -1
Source: https://mathoverflow.net/questions/134578

For finite groups one can use Tate cohomology: degree -1 is the kernel
of the norm from coinvariants to invariants. The theorem constructs this map
and identifies its kernel with norm-zero elements modulo coinvariant relations.
Taking `k = ℤ` covers arbitrary abelian group coefficients; `k = ℚ` covers
rational representations. This is not negative ordinary derived-functor cohomology.
-/
namespace OMA.S_mo_134578

theorem main : ∀ (k : Type) [CommRing k] (G : Type) [Fintype G] [Group G]
    (M : Type) [AddCommGroup M] [Module k M] (ρ : Representation k G M),
    let R : Submodule k M :=
      Submodule.span k {x : M | ∃ g : G, ∃ m : M, x = ρ g m - m}
    ∃ N : M →ₗ[k] M, ∃ D : (M ⧸ R) →ₗ[k] ρ.invariants,
      (∀ m, N m = ∑ g : G, ρ g m) ∧
      R ≤ N.ker ∧
      (∀ m, (D (R.mkQ m) : M) = N m) ∧
      Nonempty ((N.ker ⧸ R.comap N.ker.subtype) ≃ₗ[k] D.ker) := by
  sorry
end OMA.S_mo_134578
