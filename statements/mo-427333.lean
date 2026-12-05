import Mathlib

/-! # A quantity computed from weights of representations -- Have you seen it?
https://mathoverflow.net/questions/427333

The quantity is the normalized shift of the quadratic Casimir eigenvalue
from the squared length of the highest weight. We use Cartan and positive-root
coordinates, with each root vector paired with the opposite root vector dual
under the invariant form. The commutator of the two acts on a weight vector
by the pairing of that weight with the root. -/
namespace OMA.S_mo_427333

open scoped BigOperators

theorem main :
    ∀ (H V I : Type) [AddCommGroup H] [Module ℂ H]
      [AddCommGroup V] [Module ℂ V] [Fintype I]
      (B : H →ₗ[ℂ] H →ₗ[ℂ] ℂ) (α : I → H) (μ : H)
      (n : ℕ) (h hDual : Fin n → H)
      (cartan : H →ₗ[ℂ] Module.End ℂ V)
      (raising lowering : I → Module.End ℂ V) (v : V),
      (∀ x : H, (∑ j, B x (hDual j) • h j) = x) →
      (∀ x : H, cartan x v = B μ x • v) →
      (∀ i, raising i v = 0) →
      (∀ i (w : V), raising i (lowering i w) - lowering i (raising i w) =
        cartan (α i) w) →
      v ≠ 0 → B μ μ ≠ 0 →
      let ρ := (2 : ℂ)⁻¹ • ∑ i, α i
      let C := (∑ j, cartan (h j) * cartan (hDual j)) +
        ∑ i, (raising i * lowering i + lowering i * raising i)
      ∃! c : ℂ, C v = c • v ∧
        (c - B μ μ) / B μ μ = 2 * B μ ρ / B μ μ := by sorry

end OMA.S_mo_427333
