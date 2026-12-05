import Mathlib

/-!
# Saturation inside a prescribed pair of modules

Source: https://mathoverflow.net/questions/212368.
The module of type lam is the finite product of cyclic quotients by the
corresponding powers of the maximal ideal. For a finite index set this
product is also the direct sum. Inside L, the intersection with N is
the preimage of N under the inclusion of L in M.
-/

namespace OMA.S_mo_212368

open IsLocalRing

def IsPartition (lam : List ℕ) : Prop :=
  lam.Pairwise (· ≥ ·) ∧ ∀ s ∈ lam, 0 < s

abbrev TypeModule (R : Type) [CommRing R] [IsLocalRing R] (lam : List ℕ) :=
  ∀ i : Fin lam.length, R ⧸ (maximalIdeal R ^ lam.get i)

def HasType (R M : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (lam : List ℕ) : Prop :=
  Nonempty (M ≃ₗ[R] TypeModule R lam)

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Finite (ResidueField R)]
      (M : Type) [AddCommGroup M] [Module R M] [Finite M]
      (N : Submodule R M) (lam μ ν : List ℕ) (n : ℕ),
      IsPartition lam → IsPartition μ → IsPartition ν → 0 < n →
      HasType R M (lam.map (n * ·)) →
      HasType R N (μ.map (n * ·)) →
      HasType R (M ⧸ N) (ν.map (n * ·)) →
      ∃ L : Submodule R M,
        HasType R L lam ∧ HasType R (N.comap L.subtype) μ ∧
          HasType R (L ⧸ N.comap L.subtype) ν := by
  sorry

end OMA.S_mo_212368
