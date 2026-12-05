import Mathlib

/-!
# Is every pointwise-weakly continuous one-parameter group of automorphisms of B(H) given by a Hamiltonian?

Source: https://mathoverflow.net/questions/466328 (Ruy, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `H` be a Hilbert space, `B(H)` the von Neumann algebra of all bounded
operators on `H`, and let `σ` be a one-parameter group of automorphisms of `B(H)`, meaning
simply that `σ` is a group homomorphism `ℝ → Aut(B(H))`, where `Aut(B(H))` is the group formed
by all *-automorphisms of `B(H)`. Call `σ` pointwise-weakly continuous if for every
`A ∈ B(H)` and every `ξ, η ∈ H` the map `t ↦ ⟨σ_t(A) ξ, η⟩` is continuous. Is every
pointwise-weakly continuous one-parameter group of automorphisms given by a Hamiltonian, that
is, of the form `σ_t(A) = e^{itH} A e^{-itH}` for a (possibly unbounded, densely defined)
self-adjoint operator `H`?

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* `H` is a complex Hilbert space.
* By Stone's theorem, the groups `t ↦ e^{itH}` with `H` self-adjoint are exactly the strongly
  continuous one-parameter groups of unitary operators. The conclusion is stated in that
  form: there is a strongly continuous one-parameter unitary group `U` with
  `σ_t(A) = U_t A U_t*` for all `t` and `A`. This avoids the functional calculus of
  unbounded operators.

Status (not part of the statement): the author of the source says he proved the statement and
asks for a reference; no answer was posted.

Not stated here: the second question of the source (where the bounded-weak topology is used).
-/

namespace OMA.S_mo_466328

universe u

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) →
      (∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η) →
      ∃ U : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, U (s + t) = U s * U t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
  sorry

end OMA.S_mo_466328
