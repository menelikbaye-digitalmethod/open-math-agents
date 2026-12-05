import Mathlib

/-!
# MathOverflow 373448: If a PID has no nonzero divisible elements, then is the same true of its finitely-generated modules?

Source: https://mathoverflow.net/questions/373448
Credit: @YevhenDiachenko0

Question 1 of the post: let `R` be a PID and suppose that some finitely generated `R`-module `M`
contains a nonzero `ℤ`-divisible element. Does `R` then contain a nonzero `ℤ`-divisible element?
As in the post, `x` is `ℤ`-divisible when for every integer `n ≠ 0` there is `y` with `n y = x`
(here `n • y` is the integer scalar action of the additive group).
A PID is a commutative ring with `IsDomain` and `IsPrincipalIdealRing` (fields are allowed, as usual
in Mathlib). The claim is stated in the question's direction (the expected answer was yes); rings and
modules are taken in `Type`.
-/

namespace OMA.S_mo_373448

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
    (∃ x : M, x ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ y : M, n • y = x) →
    ∃ r : R, r ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ s : R, n • s = r := by
  sorry

end OMA.S_mo_373448
