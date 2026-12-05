import Mathlib

/-!
# Can one avoid using Brouwer's fixed point theorem in this approach to Hartman-Grobman theorem?

Source: https://mathoverflow.net/questions/497485
Credit: @Andyi955

In the discrete-time Hartman-Grobman theorem on a (possibly infinite-dimensional) real Banach
space `X`, let `A : X ≃L[ℝ] X` be a hyperbolic continuous linear isomorphism with an
`A`-invariant splitting `X = E_s ⊕ E_u` given by complementary continuous linear projections
`Ps, Pu : X →L[ℝ] X` (`Ps + Pu = id`, `Ps ∘ Ps = Ps`, `Ps ∘ A = A ∘ Ps`) such that `A`
contracts uniformly on `E_s` and `A⁻¹` contracts uniformly on `E_u` with factor `c ∈ [0, 1)`.

For a bounded Lipschitz perturbation `ψ : X → X` with `ψ 0 = 0` and sufficiently small Lipschitz
constant `δ > 0`, put `F = A + ψ`. Fedja's approach constructs a bounded continuous conjugacy
perturbation `Φ : X → X` with `Φ 0 = 0` so that `h = id + Φ` satisfies `A ∘ h = h ∘ F`, and
asks whether surjectivity of `h` (hence invertibility as a homeomorphism `X ≃ₜ X`) can fail at
the final step in the infinite-dimensional Banach space setting where Brouwer's fixed point
theorem is unavailable.

The theorem states that nothing goes wrong in arbitrary real Banach spaces: there exists `δ > 0`
such that for every bounded `δ`-Lipschitz `ψ : X → X` with `ψ 0 = 0`, a bounded continuous
conjugacy `h = id + Φ` with `Φ 0 = 0` and `A ∘ h = h ∘ F` exists, and every bounded map
`Φ : X → X` satisfying `A ∘ (id + Φ) = (id + Φ) ∘ F` makes `id + Φ` surjective and a
homeomorphism `X ≃ₜ X`.
-/

namespace OMA.S_mo_497485

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (A : X ≃L[ℝ] X) (Ps Pu : X →L[ℝ] X) (c : ℝ),
      0 ≤ c → c < 1 →
      (∀ x, Ps x + Pu x = x) →
      (∀ x, Ps (Ps x) = Ps x) →
      (∀ x, Ps (A x) = A (Ps x)) →
      (∀ x, ‖A (Ps x)‖ ≤ c * ‖Ps x‖) →
      (∀ x, ‖A.symm (Pu x)‖ ≤ c * ‖Pu x‖) →
      ∃ δ : NNReal, 0 < δ ∧
        ∀ (ψ : X → X),
          ψ 0 = 0 →
          Bornology.IsBounded (Set.range ψ) →
          LipschitzWith δ ψ →
          let F : X → X := fun x => A x + ψ x
          (∃ Φ : X → X, Continuous Φ ∧ Φ 0 = 0 ∧ Bornology.IsBounded (Set.range Φ) ∧
            ∀ x, A (x + Φ x) = F x + Φ (F x)) ∧
          (∀ Φ : X → X, Bornology.IsBounded (Set.range Φ) →
            (∀ x, A (x + Φ x) = F x + Φ (F x)) →
            Function.Surjective (fun x => x + Φ x) ∧
            ∃ h : X ≃ₜ X, ∀ x, h x = x + Φ x) := by
  sorry

end OMA.S_mo_497485
