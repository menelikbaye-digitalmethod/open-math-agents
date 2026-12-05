import Mathlib

namespace OMA.S_mo_344978

/-!
MathOverflow 344978, "Can a compact object be a nontrivial self-retract?"
(https://mathoverflow.net/questions/344978).

For a finitely presentable object `X` of a locally finitely presentable category the asker asks
whether there can be a nontrivial idempotent on `X` whose fixed points are isomorphic to `X`,
listing as instances: "Can a finitely-presentable module be a nontrivial retract of itself?"

We formalise this module instance (the category of left modules over a ring is locally finitely
presentable, with the finitely presented modules as its finitely presentable objects): there are
a ring `R`, a finitely presented left `R`-module `M` and an idempotent `R`-linear `e : M → M`,
`e ≠ id`, whose image (= its fixed points) is isomorphic to `M`. `main` states the positive
answer.
-/

theorem main :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.FinitePresentation R M ∧
        ∃ e : M →ₗ[R] M, e ∘ₗ e = e ∧ e ≠ LinearMap.id ∧ Nonempty (LinearMap.range e ≃ₗ[R] M) := by
  sorry

end OMA.S_mo_344978
