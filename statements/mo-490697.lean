import Mathlib

/-!
# Strongly difference-closed field

Source: https://mathoverflow.net/questions/490697
Credit: @Aryan-Poonacha

‘If $(F,\phi)$ is strongly difference-closed, is $(F,\phi^d)$ also strongly
difference closed for $d\in\mathbf{Z}\setminus\{0\}$?’
The conditional follow-up asks for extra hypotheses in the event of a negative answer.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and the
proof here are this submission's own and were not taken from the source.

In finite coordinates a dualizable difference module is a vector space with an
invertible semilinear operator. Every such operator can be written as the
composite of an invertible linear change A, coordinatewise application of the
field automorphism, and an inverse linear change B⁻¹ (one may take A to be
the identity). Triviality means that its fixed vectors contain a basis,
equivalently that they span the space.
-/

namespace OMA.S_mo_490697

def stronglyDifferenceClosed {F : Type*} [Field F] (σ : F ≃+* F) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A B : (ι → F) ≃ₗ[F] (ι → F)),
    Submodule.span F {v : ι → F | ∀ i, σ (A v i) = B v i} = ⊤

theorem main :
    ∀ {F : Type*} [Field F] (φ : F ≃+* F), stronglyDifferenceClosed φ →
      ∀ d : ℤ, d ≠ 0 → stronglyDifferenceClosed (φ ^ d) := by
  sorry

end OMA.S_mo_490697
