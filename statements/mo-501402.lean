import Mathlib
/-! # Homotopy types of schemes in the Zariski topology
https://mathoverflow.net/questions/501402

Irreducible schemes are contractible, without an affineness hypothesis. More generally,
for arbitrary affine schemes the affine-line projection preserves ordinary homotopy type.
-/
namespace OMA.S_mo_501402
open AlgebraicGeometry Polynomial
universe u
theorem main : (∀ (X : Scheme.{u}) [IrreducibleSpace X], ContractibleSpace X) ∧
    (∀ (R : Type u) [CommRing R], ∃ e : ContinuousMap.HomotopyEquiv (PrimeSpectrum (Polynomial R)) (PrimeSpectrum R),
      ∀ x, e x = PrimeSpectrum.comap Polynomial.C x) := by sorry
end OMA.S_mo_501402
