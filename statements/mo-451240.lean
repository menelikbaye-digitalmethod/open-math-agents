import Mathlib

/-!
# Von Neumann algebras as complemented subspaces

Source: https://mathoverflow.net/questions/451240 (Onur Oktay, CC BY-SA 4.0).
Credit: @jeremyfo

The source: does there exist a non-injective von Neumann algebra `M ⊆ B(H)`, which is a
complemented Banach subspace of `B(H)`?

`main` states that such an algebra exists. A proof that every von Neumann algebra
complemented in `B(H)` is injective is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `H` is a complex Hilbert space and a von Neumann algebra on `H` is a *-subalgebra of `B(H)`
  equal to its double commutant (Mathlib's `VonNeumannAlgebra`).
* `M` is a complemented Banach subspace of `B(H)` when there is a bounded linear projection
  of `B(H)` onto `M`.
* `M` is injective when there is a projection of norm one of `B(H)` onto `M`. This is the
  usual definition for a von Neumann algebra acting on `H`.

Status (not part of the statement): the source says the problem was still open as of 2013
and asks for its current status; no answer was posted.
-/

namespace OMA.S_mo_451240

theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H),
      (∃ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), (∀ a, P a ∈ M) ∧ ∀ a ∈ M, P a = a) ∧
      ¬ ∃ P : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H), ‖P‖ ≤ 1 ∧ (∀ a, P a ∈ M) ∧ ∀ a ∈ M, P a = a := by
  sorry

end OMA.S_mo_451240
