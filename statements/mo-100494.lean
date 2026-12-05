import Mathlib

/-!
# Preduals of $\ell_1$

Source: https://mathoverflow.net/questions/100494
Credit: @jeanfw

Question, as the source states it: "Let X be a Banach lattice with dual isomorphic to ℓ₁.
Must X be isomorphic to C(K) for some countable K?"

Conventions (standard readings, none stated otherwise in the source):
* A (real) Banach lattice is a real Banach space with a lattice order making it an ordered
  vector space (`IsOrderedAddMonoid`, `PosSMulMono`) whose norm is solid (`HasSolidNorm`:
  `|x| ≤ |y| → ‖x‖ ≤ ‖y‖`).
* The dual is the Banach space of continuous linear functionals, `StrongDual ℝ X`, and ℓ₁ is
  the real sequence space `lp (fun _ : ℕ => ℝ) 1`.
* "Isomorphic" is isomorphism of Banach spaces: a linear homeomorphism (`≃L[ℝ]`), in both
  places. No lattice structure is required of the isomorphism with `C(K)`.
* `K` is a countable compact Hausdorff space and `C(K)` is the space of real continuous
  functions on it with the supremum norm. A countable space is in bijection with a subtype
  of `ℕ`, so quantifying over `K : Type` loses nothing.

`main` states the positive answer.
-/

namespace OMA.S_mo_100494

universe u

theorem main :
    ∀ (X : Type u)
      [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
      [NormedSpace ℝ X] [PosSMulMono ℝ X] [CompleteSpace X],
      Nonempty (StrongDual ℝ X ≃L[ℝ] lp (fun _ : ℕ => ℝ) 1) →
      ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K),
        Countable K ∧ Nonempty (X ≃L[ℝ] C(K, ℝ)) := by
  sorry

end OMA.S_mo_100494
