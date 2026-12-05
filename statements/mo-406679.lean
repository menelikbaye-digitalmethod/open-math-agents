import Mathlib
/-!
# Monomial ideals for base-restricted plane partitions
Source: https://mathoverflow.net/questions/406679
Credit: @RGerhardt-Pressmind.

Take the base G to be the allowed pairs of exponents (Fin N × Fin M, or
one factor infinite). The standard monomials of the thickened affine line
k[x,y,z]/(x^N,y^M) have exponents G × ℕ. Omit a relation for an infinite
side. An upper set of surviving monomials is a monomial ideal. Its finite
complement is a basis of its finite-length quotient. The theorem recovers
the plane partition, its finite support and its boxes with the same volume.
It applies to any partially ordered base, in particular both strip cases.
-/
namespace OMA.S_mo_406679
open Set
theorem main : ∀ {G : Type} [PartialOrder G] (I : Set (G × ℕ)),
    IsUpperSet I → Iᶜ.Finite →
    ∃! h : G → ℕ, Antitone h ∧ (∀ g z, (g,z) ∈ I ↔ h g ≤ z) ∧
      {g | h g ≠ 0}.Finite ∧ Nonempty ((Iᶜ : Set (G × ℕ)) ≃ (Σ g, Fin (h g))) := by
  sorry
end OMA.S_mo_406679
