import Mathlib

/-!
# Flatness of a module over completion of a local ring

Source: https://mathoverflow.net/questions/501528 (the L, 12 October 2025)

Question (MathOverflow 501528).

> Let $(A,m)$ be a commutative noetherian local ring, with $\hat{A}$ its $m$-adic completion.
> Let $F$ be an $\hat{A}$-module, and suppose that $F$ is flat over $A$. Does it follow that $F$ is flat over $\hat{A}$?

`main` states the negative answer: there exist a commutative noetherian local ring `A`
and a module `F` over its `m`-adic completion `AdicCompletion (IsLocalRing.maximalIdeal A) A`
such that `F` is flat over `A` (with the restricted `A`-module structure encoded by
`IsScalarTower`) but not flat over `AdicCompletion (IsLocalRing.maximalIdeal A) A`.
-/

namespace OMA.S_mo_501528

/-- There exist a commutative noetherian local ring `A` and a module `F` over its
`m`-adic completion `Â` such that `F` is flat over `A` (via restriction of scalars)
but not flat over `Â`. -/
theorem main :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (_ : IsLocalRing A)
      (F : Type) (_ : AddCommGroup F)
      (_ : Module (AdicCompletion (IsLocalRing.maximalIdeal A) A) F)
      (_ : Module A F)
      (_ : IsScalarTower A (AdicCompletion (IsLocalRing.maximalIdeal A) A) F),
      Module.Flat A F ∧ ¬ Module.Flat (AdicCompletion (IsLocalRing.maximalIdeal A) A) F := by
  sorry

end OMA.S_mo_501528
